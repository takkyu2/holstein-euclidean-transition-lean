"""Deterministic one-up-electron test of complex heat traces and currents.

Four sites on a cycle.  The sites in order alternate sublattices.
Only the displayed charge block is used.  No random inputs.
"""
from itertools import product
from math import exp, factorial, sqrt
import numpy as np
import scipy
from scipy.linalg import eigh, expm

t, mu, beta = 0.39, 0.11, 7.0
angle = 0.42 + 0.37j
eps = 0.006


def displacement(k):
    # Normal order. The triangular factors form the exact compression.
    b = np.diag(np.sqrt(np.arange(1, k+1)), k=1)
    tri = sum(np.linalg.matrix_power(b, j)/factorial(j) for j in range(k+1))
    return exp(-0.5)*tri.T @ expm(-b)


def cycle(k):
    eye = np.eye(k+1)
    plus = displacement(k)
    n = (k+1)**4
    atomic = np.tile([sum(ns)+0.5+2*mu for ns in product(range(k+1), repeat=4)], 4)
    forward = np.zeros((4*n, 4*n))
    for j in range(4):
        arrival = (j+1) % 4
        factors = [eye]*4
        factors[j], factors[arrival] = plus.T, plus
        block = np.kron(np.kron(*factors[:2]), np.kron(*factors[2:]))
        forward[n*arrival:n*(arrival+1), n*j:n*(j+1)] = block
    return atomic, forward


def gen(d, f, s, a, b):
    return beta*(t*(a*np.exp(1j*s/8)*f + b*np.exp(-1j*s/8)*f.T) - np.diag(d))


def z(d, f, s):
    return np.trace(expm(gen(d, f, s, 1, 1)))


def spectral(d, f):
    # Duhamel current covariance in an independently diagonalized basis.
    e, q = eigh(beta*(t*(f+f.T)-np.diag(d)))
    db = (1j*beta*t/8) * (q.T @ (f-f.T) @ q)
    ddb = -(beta*t/64) * np.diag(q.T @ (f+f.T) @ q)
    r = e[:,None] - e[None,:]
    phi = np.divide(np.expm1(r), r, out=np.ones_like(r), where=r != 0)
    return -np.average(ddb + np.sum(phi * np.abs(db)**2, axis=0), weights=np.exp(e))


print("NumPy", np.__version__, "SciPy", scipy.__version__, "deterministic, no seed")
print("4-site ring, one up electron, t mu beta angle step", t, mu, beta, angle, eps)
print("K dim realZ complexZ.re complexZ.im even-error dual-ratio curvature Duhamel difference")
for k in (0, 1, 2):
    d, f = cycle(k)
    u = z(d, f, 0)
    complex_z = z(d, f, angle)
    rev = abs(z(d, f, -angle) - complex_z)
    # Independent multipliers, not conjugates. Take the maximizing contraction
    # via singular values and the sharp exponential of the Hermitian part.
    g = gen(d, f, angle, 1.2-0.24j, -0.41+0.12j)
    amplitude = np.linalg.svd(expm(g), compute_uv=False).sum()
    dual_ratio = amplitude/np.exp(np.linalg.eigvalsh((g+g.conj().T)/2)).sum()
    curvature = -2*np.log((z(d, f, eps)/u).real)/eps**2
    spec = spectral(d, f)
    print(k, len(d), *(f"{x:.11g}" for x in
                       (u.real, complex_z.real, complex_z.imag, rev, dual_ratio,
                        curvature, spec, abs(curvature-spec))))
    assert u.real > 0 and abs(u.imag) < 1.e-11
    assert abs(complex_z.imag) > 1.e-6 and rev < 1.e-10
    assert 0 < dual_ratio <= 1+1.e-10
    assert abs(curvature-spec) < 2.e-7 and spec > 1.e-5
