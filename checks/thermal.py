"""Independent displaced-basis check.  All arrays use physical occupation bits.
No sampling.  One isolated m=1 cell, no self-identifications or auxiliary sites.
"""
import math
from itertools import product

import numpy as np
import scipy
from scipy.linalg import eigh, eigvalsh, expm
from scipy.special import eval_genlaguerre

J = math.exp(-2)*(1-math.exp(-2))/2
delta = math.exp(2)
b = 2.0
field = 0.07
u = 3.0


def displacement(k, shift):
    # Normal-ordered displacement, computed with Laguerre polynomials.
    def entry(n, j):
        lo, hi = sorted((n, j))
        pref = math.sqrt(math.factorial(lo)/math.factorial(hi))
        base = shift if n >= j else -shift
        return (pref * math.exp(-0.5*shift**2) * base**(hi-lo)
                * eval_genlaguerre(lo, hi-lo, shift**2))
    return np.array([[entry(n, j) for j in range(k+1)] for n in range(k+1)])


def remove(a):
    c = np.zeros((16, 16))
    for x in range(16):
        if x & (1 << a):
            c[x ^ (1 << a), x] = (-1)**((x & ((1 << a)-1)).bit_count())
    return c


def matrices(k):
    c = [remove(i) for i in range(4)]
    left, right = c[:2], c[2:]
    basis = np.eye(k+1)
    down, up = displacement(k, -1.), displacement(k, 1.)
    hop = np.kron(sum(r.T @ l for l, r in zip(left, right)), np.kron(down, up))
    annihilate = np.kron(c[0], np.kron(down, basis))
    h = (k+1)**2
    labels = np.repeat(np.arange(16), h)
    charge = np.array([int(m).bit_count()-2 for m in labels])
    e = np.array([x+y+0.5*((int(m) & 3).bit_count()%2 + (int(m) >> 2).bit_count()%2)
                  for m,x,y in product(range(16),range(k+1),range(k+1))])
    return e, hop + hop.T, charge, annihilate, h*np.array([0, 3, 12, 15])


def evaluate(data, t):
    e, hop, charge, annihilate, low = data
    beta = b/t**2
    z = np.diag(np.array([-2., 0., 0., 2.]))
    spin = -field*z
    spin[1:3, 1:3] -= 2*J*np.array([[delta, 1], [1, delta]])
    eff = expm(-b*spin)
    ideal_z = np.trace(eff)
    h0 = np.diag(e-t*t*field*charge) - t*hop
    # Independent sign check before exponentiation.
    keep = e > 0
    sw = -(hop[low][:,keep]/e[keep]) @ hop[keep][:,low] - field*z
    assert sw[1,2] < 0 and np.max(np.abs(sw-spin)) < 0.02
    # Use exact charge blocks, avoiding spurious mixing of parity.
    es, vecs = np.zeros(len(e)), np.zeros_like(h0)
    for n in range(-2, 3):
        take = np.ix_(charge == n, charge == n)
        es[charge == n], vecs[take] = eigh(h0[take])
    weights = np.exp(-beta*es)
    part = np.sum(weights)
    rho = (vecs*(weights/part)) @ vecs.T
    rho[np.ix_(low,low)] -= eff/ideal_z
    dual = sum(np.sum(np.abs(eigvalsh(rho[np.ix_(charge == n, charge == n)])))
               for n in range(-2,3))
    odd = charge%2 == 1
    shift_ratio = np.sum(np.exp(-beta*(es-0.125*odd))) / part
    # Normalized word with one annihilation and its adjoint.
    mat = vecs[:,odd].T @ annihilate @ vecs[:,~odd]
    val = np.exp(-u*es[odd]) @ (mat**2) @ np.exp(-(beta-u)*es[~odd]) / part
    assert 0 < val <= 2*math.exp(-u/8) and 1-1e-12 <= shift_ratio <= 2
    return sw[1,2], np.log(part/ideal_z), dual, shift_ratio, val


print("numpy", np.__version__, "scipy", scipy.__version__, "deterministic, no seed")
print("isolated cell m=1, beta=b/t^2, mu=t^2 H, b H u", b, field, u)
print("target two-hop transfer", -2*J, "T2 bound", 2*math.exp(-u/8))
print("K t SW12 log(Z/Zeff) Gibbs-trace-norm shifted-Z-ratio two-point-word")
for k in (3, 5, 7, 9):
    data = matrices(k)
    for t in (0.04, 0.016, 0.008, 0.003, 0.001):
        values = evaluate(data, t)
        print(k, t, *(format(x, ".13g") for x in values))
    if k == 9:
        assert abs(values[0] + 2*J) < 1e-7 and values[2] < 0.01
