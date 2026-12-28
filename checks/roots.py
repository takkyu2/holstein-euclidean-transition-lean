"""Gaussian checks for normalization, root choice and overlapping displacements."""
import itertools
import platform

import numpy as np

SEED = 805136
rng = np.random.default_rng(SEED)
print("seed", SEED, "python", platform.python_version(), "numpy", np.__version__)


def incidence(d, length):
    points = list(itertools.product(range(length), repeat=d))
    rows = []
    for x in points:
        for i in range(d):
            y = list(x)
            y[i] = (y[i] + 1) % length
            row = np.zeros(len(points))
            row[points.index(x)] += 1
            row[points.index(tuple(y))] -= 1
            rows.append(row)
    return np.array(rows)


# Triple denotes x'Hx/2 - b'x + c.
def drift(model, f, g, k):
    h, b, c = model
    return (h, b + k*g - h@f,
            c + f@h@f/2 - (b+k*g)@f + k*(g@g)/2)


def eliminate(model, axes):
    h, b, c = model
    t = axes.T@h@axes
    logdet = np.linalg.slogdet(t)[1]
    cov = axes@np.linalg.solve(t, axes.T)
    return (h - h@cov@h, b - h@cov@b,
            c - b@cov@b/2 + (logdet - t.shape[0]*np.log(2*np.pi))/2)


def restore(model, axes, k):
    h, b, c = eliminate(model, axes)
    proj = axes@np.linalg.solve(axes.T@axes, axes.T)
    z = np.zeros_like(b)
    dummy = eliminate((k*np.eye(h.shape[0]), z, 0.), axes)[2]
    return h + k*proj, b, c - dummy


def log_int(model, point, axes, test):
    # b is complex for the Fourier test. All combinations are bilinear.
    h, b, c = model
    h, b, c = eliminate((h, b+1j*test, c), axes)
    return -point@h@point/2 + b@point - c


def check(d, length, reps):
    delta = incidence(d, length)
    n, sites = delta.shape
    err = np.zeros(5)
    invalid = 0.
    for _ in range(reps):
        k = 1 + rng.uniform()*5
        model = (np.diag(k*rng.uniform(.98, 1.02, size=n)), np.zeros(n), 0.)
        point = rng.normal(size=n)
        first, second, other = rng.choice(sites, 3, replace=False)
        old = delta[:, [first, second]]
        new = delta[:, [other, first]]
        free = np.all(np.column_stack([old, new]) == 0, axis=1)
        test = rng.normal(size=n)*free
        f, g, u, v = rng.normal(size=(4, n))
        excluded = np.all(old == 0, axis=1)
        v *= excluded
        roots = [np.delete(delta, j, axis=1) for j in (0, first, second, other)]
        logs = np.array([log_int(model, point, t, test) for t in roots])
        err[0] = max(err[0], np.max(np.abs(logs-logs[0])))
        # Without disjointness the missing cross term is generally large.
        raw = drift(drift(model, f, g, k), u, v, k)
        fused = drift(model, f+u, g+v, k)
        gap = log_int(raw, point, roots[0], test) - log_int(fused, point, roots[1], test)
        invalid = max(invalid, abs(gap))
        err[4] = max(err[4], abs(gap-k*v@(g-f)))
        f[excluded] = 0
        g[excluded] = 0
        for i, j in itertools.product([-1, 1], repeat=2):
            direct = drift(model, i*f+j*u, i*g+j*v, k)
            ref = log_int(direct, point, roots[0], test)
            a = drift(model, i*f, i*g, k)
            both = drift(a, j*u, j*v, k)
            saved = drift(restore(a, old, k), j*u, j*v, k)
            for m, x in enumerate([both, saved, restore(saved, new, k)], 1):
                err[m] = max(err[m], abs(log_int(x, point, roots[m], test) - ref))
    print("d", d, "L", length, "reps", reps, "sign choices", 4)
    print("max abs log-integral discrepancy for roots, sum, first, both, correction",
          " ".join("%.4e" % x for x in err))
    print("negative control without disjointness, largest missing term %.4e" % invalid)
    assert invalid > 1.
    assert np.max(err) < 1.e-9


check(2, 4, 90)
check(3, 3, 60)
