"""Direct projection of seams on small tori. All edge labels are integers."""
import itertools
import math
import platform

import numpy as np

SEED = 629288
rng = np.random.default_rng(SEED)
print("seed", SEED, "python", platform.python_version(), "numpy", np.__version__)
for d, L in ((2, 3), (2, 6), (3, 3), (3, 4)):
    sites = list(itertools.product(range(L), repeat=d))
    edges = [(x, j) for x in sites for j in range(d)]
    m = len(sites)
    grad = np.zeros((len(edges), m))
    seam = np.zeros((len(edges), d))
    constant = np.zeros_like(seam)
    for i, (x, j) in enumerate(edges):
        y = list(x)
        y[j] = (x[j]+1) % L
        grad[i, sites.index(x)] = 1
        grad[i, sites.index(tuple(y))] = -1
        seam[i, j] = float(x[j] == 0)
        constant[i, j] = 1/L
    # Pin the last site and explicitly eliminate the other variables.
    g = grad[:, :-1]
    proj = np.eye(len(edges)) - g@np.linalg.solve(g.T@g, g.T)
    a = np.max(np.abs(proj@seam - constant))
    b = np.max(np.abs(seam.T@proj@seam - L**(d-2)*np.eye(d)))
    c = wrong = angle = 0.
    for _ in range(32):
        n = rng.integers(-1, 2, size=len(edges))
        w = rng.integers(-3, 4, size=d)
        f = rng.integers(-6, 7, size=m)
        delta = grad@f + seam@w
        centered = proj@(n+delta) - proj@n
        c = max(c, np.linalg.norm(centered - constant@w))
        wrong = max(wrong, np.linalg.norm(centered))
        # Integer gradients preserve a cosine measured on the real lift.
        theta = rng.normal(size=m)
        val = theta[0]-theta[1]
        angle = max(angle, abs(math.cos(val) -
                               math.cos(val+2*math.pi*(f[0]-f[1]))))
    print("d", d, "L", L, "max errors field,Gram,representative,angle",
          " ".join("%.4e" % x for x in (a,b,c,angle)))
    print("negative control dropping harmonic part, max error %.4e" % wrong)
    assert max(a,b,c,angle) < 1.e-10
    assert wrong > 1
