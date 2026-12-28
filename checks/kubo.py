"""Check the bare-pair Kubo normalization and the finite-section commutators.

Two-site Hubbard–Holstein cell with both oscillators and all charge sectors.
K is the largest shifted oscillator number.  No sampling or fitted data.
"""
from math import exp, factorial, sqrt
import numpy as np
import scipy
from scipy.linalg import eigh, expm_frechet

V = 2
BETA, T, MU = 3.25, 0.23, 0.11


def displacement(z, k):
    # Closed rectangular block of the infinite displacement in normal order.
    def triangular(x):
        b = np.zeros((k + 1, k + 1))
        for i in range(k + 1):
            for j in range(i + 1):
                b[i, j] = sqrt(factorial(i) / factorial(j)) * x**(i-j) / factorial(i-j)
        return b
    return exp(-z*z/2) * triangular(z) @ triangular(-z).T


def remove(bit):
    # Up on both sites, followed by down on both sites.
    c = np.zeros((16, 16))
    for j in range(16):
        if j & (1 << bit):
            c[j ^ (1 << bit), j] = (-1)**(j % (1 << bit)).bit_count()
    return c


def evaluate(k):
    eye = np.eye(k + 1)
    a = np.diag(np.sqrt(np.arange(1., k + 1)), 1)
    n = np.diag(np.arange(k + 1, dtype=float))
    w = displacement(-2., k)
    step = displacement(-1., k)
    # The exact commutator in the finite section, including the boundary.
    comm_error = np.max(abs(n @ w - w @ n + 2*(a.T @ w + w @ a)))
    proj = eye.copy()
    proj[-1, -1] = 0.
    shift_error = np.max(abs(a @ w - proj @ (w @ a - 2*w)))
    assert max(comm_error, shift_error) < 1.e-12

    c = [remove(i) for i in range(4)]
    counts = [c[i].T @ c[i] + c[2+i].T @ c[2+i] for i in range(V)]
    q = [b - np.eye(16) for b in counts]
    e = sum((np.eye(16) - b@b)/2 - MU*b for b in q)
    hop = np.kron(c[1].T @ c[0] + c[3].T @ c[2], np.kron(step, step.T))
    ham = (np.kron(e, np.kron(eye, eye))
           + np.kron(np.eye(16), np.kron(n, eye) + np.kron(eye, n))
           - T * (hop + hop.T))

    def mean_pair(overlap):
        return (np.kron(c[2] @ c[0], np.kron(overlap, eye))
                + np.kron(c[3] @ c[1], np.kron(eye, overlap))) / V

    d = mean_pair(w)
    # expm_frechet(A,B) integrates exp((1-s)A) B exp(sA) on 0 <= s <= 1.
    heat, linear = expm_frechet(-BETA*ham, d.T)
    z = np.trace(heat)
    state = heat / z
    assert abs(np.trace(state @ d)) < 1.e-13
    chi = BETA * V * np.trace(linear @ d) / z

    # Independent evaluation using the logarithmic mean in the exact spectrum.
    vals, u = eigh(ham)
    p = np.exp(-BETA*vals)
    p /= p.sum()
    gap = vals[:, None] - vals[None, :]
    arg = BETA*abs(gap)
    factor = np.divide(-np.expm1(-arg), arg, out=np.ones_like(arg), where=arg > 0.)
    kernel = np.maximum(p[:, None], p[None, :]) * factor

    def spectral(x):
        return BETA * V * np.sum(kernel * (u.T @ x @ u)**2)

    error = abs(spectral(d) - chi)
    f0 = np.trace(state @ d.T @ d)
    f1 = np.trace(state @ d @ d.T)
    h = ham @ d - d @ ham
    double = np.trace(state @ (d.T @ h - h @ d.T))
    matrix = (u.T @ d @ u)**2
    double_spec = np.sum(matrix * gap * (p[None, :] - p[:, None]))
    comm = np.linalg.norm(d.T @ d - d @ d.T, 2)
    e0 = 4*(8*T + abs(MU)) + 16/BETA
    bound = 12 + 128*T + 4*abs(MU) + 4*e0
    assert comm <= 2/V + 1.e-13 and -1.e-13 <= double <= bound/V
    assert abs(double_spec - double) < 1.e-11
    # Integrate the two endpoint tangent bounds before using absolute constants.
    lower = (f0 + f1)/2 - BETA*double/6
    assert lower - 1.e-13 <= chi/(BETA*V) <= (f0 + f1)/2 + 1.e-13
    assert error < 1.e-11
    # Negative control: projecting between single-electron legs changes D.
    bias = abs(spectral(mean_pair(step @ step)) - chi)
    assert bias > 1.e-6
    return f0, f1, chi, error, double, abs(double_spec-double), comm_error, shift_error, bias


print("numpy", np.__version__, "scipy", scipy.__version__, "deterministic, no seed")
print("spinful dimer, U=g=omega=1, beta t mu", BETA, T, MU)
print("K F(0) F(1) chi abs_error double spectral_error comm_error projected_error bad_pair_bias")
for cutoff in (0, 1, 2, 3, 4, 5):
    print(cutoff, *(format(x, ".12g") for x in evaluate(cutoff)))
print("PASS bare pair, Frechet derivative, logarithmic mean and commutator checks")
