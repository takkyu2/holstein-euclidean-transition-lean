"""Independent finite checks for the real-variable and discrete harmonic bounds."""
import itertools
import platform

import numpy as np

SEED = 727418
rng = np.random.default_rng(SEED)
print("seed", SEED, "python", platform.python_version(), "numpy", np.__version__)


def orth(a):
    return np.linalg.qr(a, mode="reduced")[0]


def reduce(h, d):
    return h - h @ d @ np.linalg.solve(d.T @ h @ d, d.T @ h)


def fill(h, d):
    q = orth(d)
    return reduce(h, d) + q @ q.T


def wave():
    # Use nonorthogonal bases. Quadratic coefficients are in units of k.
    n = 12
    eye = np.eye(n)
    steps = 128
    worst = np.zeros(4)
    for _ in range(steps):
        q = orth(rng.normal(size=(n, n)))
        h = (q * rng.uniform(.96, 1.04, n)) @ q.T
        d = rng.normal(size=(n, 7))
        a, b = d[:, :4], d[:, 4:]
        b0 = (eye - orth(a) @ orth(a).T) @ b
        f = fill(h, d)
        g = fill(fill(h, a), b0)
        ab = np.linalg.slogdet(d.T @ h @ d)[1]
        ba = (np.linalg.slogdet(a.T @ h @ a)[1] +
              np.linalg.slogdet(b0.T @ fill(h, a) @ b0)[1])
        ev = np.linalg.eigvalsh(f)
        # Two independent linear increments of the cost. The free-energy
        # rectangular difference is the projected bilinear form below.
        x, y = rng.normal(size=(2, n))
        r = abs(x @ d @ np.linalg.solve(d.T @ h @ d, d.T @ y))
        cap = 5 * np.linalg.norm(x) * np.linalg.norm(y) / (4 * .96)
        assert .96 <= ev[0] <= ev[-1] <= 1.04 and r <= cap
        worst = np.maximum(worst, [np.max(np.abs(f-g)), abs(ab-ba),
                                   np.max(np.abs(ev-1)), r/cap])
    print("dimension", n, "inner rank 4 outer rank 3", "trials", steps)
    print("max Hessian difference %.9g, log determinant difference %.9g" % tuple(worst[:2]))
    print("max eigenvalue deviation %.9g, mixed difference / bound %.9g" % tuple(worst[2:]))
    assert max(worst[:2]) < 1.e-10


def lattice(d, r):
    # Integer stencil, cyclic indices. The test includes the nonsmooth
    # transition of the positive part, and the seam of the periodic box.
    L = 16*r + 6
    a = np.arange(L)
    x = np.ix_(*([np.minimum(a, L-a)] * d))
    u = sum(t*t for t in x)
    rho = np.maximum.reduce(np.broadcast_arrays(*x))
    hill = np.maximum((4*r)**2 - u, 0)**2
    limit = (160 * (rho <= 4*r) - 192 * (rho <= r)) * r**2
    high = 0
    low = -100000
    for i in range(d):
        pair = np.roll(hill, 1, i) + np.roll(hill, -1, i) - 2*hill
        assert np.all(pair <= limit)
        assert not np.any(pair[rho > 4*r])
        high = max(high, pair.max())
        low = max(low, pair[rho <= r].max())
    print("d", d, "L", L, "r", r, "inner max", low, "outer max", high,
          "bounds", -32*r*r, 160*r*r)


wave()
for args in itertools.product([2, 3], [1, 2, 3]):
    lattice(*args)
print("PASS")
