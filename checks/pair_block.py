"""One summand of the bare pair Kubo trace on the actual Z8 tori.

Keep the displaced oscillator vacuum at every site (K=0). Select the electronic
vacuum immediately after D annihilates a pair. Divide its contribution by the
vacuum Boltzmann weight, before dividing by the grand partition function.
All input is deterministic. This is not a thermodynamic calculation.
"""
from itertools import product
from math import cos, exp, factorial, fsum, pi, sqrt

import numpy as np
import scipy
from scipy import sparse
from scipy.linalg import eigh
from scipy.sparse.linalg import expm_multiply

HOP, BETA = 0.23, 3.25
FIELDS = (-0.08, 0.11)
TIMES = np.linspace(0, BETA, 5)


def neighbors(d, m, length):
    cells = list(product(range(length), repeat=d))
    # Number the left bank forwards, the right bank backwards.
    keys = list(product(cells, range(m)))
    sites = len(keys)*2
    pos = {a: j for j, a in enumerate(keys)}
    neighbors = [[] for _ in range(sites)]
    for i, (cell, label) in enumerate(keys):
        links = [(cell, q) for q in range(m)]
        for axis, step in product(range(d), (-1, 1)):
            point = list(cell)
            point[axis] = (point[axis]+step) % length
            links.append((tuple(point), label))
        for b in links:
            j = sites-1-pos[b]
            neighbors[i].append(j)
            neighbors[j].append(i)
    assert all(len(a) == len(set(a)) == m+2*d for a in neighbors)
    return neighbors


def two_body(adj):
    """Construct the signed occupation-basis block for one up and one down."""
    v = len(adj)
    size = v*v
    degree = 2*len(adj[0])
    col = np.empty((size, degree), dtype=np.int32)
    data = np.empty((size, degree))
    hop = -HOP*exp(-0.5)**2
    for i, j in product(range(v), repeat=2):
        row = i*v+j
        k = 0
        # Removing a fermion and inserting it elsewhere crosses the other
        # fermion exactly when its orbital lies strictly between the two.
        for site in adj[i]:
            crossed = min(2*i, 2*site) < 2*j+1 < max(2*i, 2*site)
            col[row, k], data[row, k] = site*v+j, -hop if crossed else hop
            k += 1
        for site in adj[j]:
            crossed = min(2*j+1, 2*site+1) < 2*i < max(2*j+1, 2*site+1)
            col[row, k], data[row, k] = i*v+site, -hop if crossed else hop
            k += 1
    h = sparse.csr_matrix((data.ravel(), col.ravel(), np.arange(size+1)*degree),
                          shape=(size, size))
    assert (h-h.T).nnz == 0
    # Two separate singly occupied sites each cost 1/2. A double costs zero.
    diag = np.ones(size)
    diag[::v+1] = 0
    h = h+sparse.diags(diag, format="csr")
    # Components of sqrt(V) D^dagger |vac>. Keep the intermediate oscillator sum.
    overlap = exp(-1)*fsum((-1)**n/factorial(n) for n in range(48))
    src = np.zeros(size)
    src[::v+1] = overlap/sqrt(v)
    # Taylor coefficients at u=0, independent of the momentum reduction.
    # One hop has zero diagonal. Returning in two hops gives the row degree.
    assert abs(src @ (h @ src)) < 1e-13
    assert abs(np.linalg.norm(h @ src)**2 - 4*exp(-6)*HOP**2*len(adj[0])) < 1e-13
    return h, src


def real_space(h, src, mu):
    size = len(src)
    a = -h+2*mu*sparse.eye(size, format="csr")
    heat = expm_multiply(a, src, start=0., stop=BETA, num=len(TIMES))
    # A block exponential integrates the vector without quadrature.
    g = sparse.bmat([[a, sparse.csr_matrix(src[:, None])],
                     [None, sparse.csr_matrix((1, 1))]], format="csr")
    last = np.zeros(size+1)
    last[-1] = 1.
    integral = expm_multiply(BETA*g, last)
    return heat @ src, src @ integral[:-1]


def momentum(d, m, length, mu, smear=False):
    # Intracell adjacency is the all-ones m by m matrix. Only the one
    # uniform label mode has eigenvalue m. Matched intercell hops act on
    # every mode. The control averages labels on each neighboring link.
    spectrum = []
    for k in product(range(length), repeat=d):
        x = 2*fsum(cos(2*pi*i/length) for i in k)
        for sign in (-1, 1):
            spectrum.append(sign*(m+x))
            spectrum.extend([0. if smear else sign*x]*(m-1))
    v = len(spectrum)
    # In the real eigenbasis of the one-body adjacency, the constant
    # diagonal matrix is the uniform superposition of equal-mode pairs.
    # Vertex transitivity keeps the contact term rank one on this orbit.
    u = np.ones(v)/sqrt(v)
    h = np.diag(1-2*mu-2*HOP*exp(-1)*np.array(spectrum))-np.outer(u, u)
    energy, q = eigh(h)
    weights = exp(-4)*(q.T @ u)**2
    factor = np.divide(-np.expm1(-BETA*energy), energy,
                       out=np.full_like(energy, BETA), where=energy != 0.)
    return np.exp(-np.outer(TIMES, energy)) @ weights, factor @ weights


if __name__ == "__main__":
    print("numpy", np.__version__, "scipy", scipy.__version__, "deterministic, no seed")
    print("K=0 U=g=omega=1 t beta", HOP, BETA, "times", *TIMES)
    print("d m L V mu C(0) C(beta) integral max_abs_time_error abs_integral_error smeared_bias")
    worst_time = worst_integral = 0.
    smallest_bias = float("inf")
    for dim, labels, side in product((2, 3), (2, 3), (3, 4)):
        adj = neighbors(dim, labels, side)
        h2, source = two_body(adj)
        assert len(adj) == 2*labels*side**dim
        trace0 = None
        for field in FIELDS:
            c, integral = real_space(h2, source, field)
            b, total = momentum(dim, labels, side, field)
            _, mixed = momentum(dim, labels, side, field, smear=True)
            err = max(abs(c-b))
            diff = abs(total-integral)
            bias = abs(total-mixed)
            worst_time = max(worst_time, err)
            worst_integral = max(worst_integral, diff)
            smallest_bias = min(smallest_bias, bias)
            assert abs(c[0]-exp(-4)) < 1e-13
            # The vacuum and the intermediate sector differ by two electrons.
            if trace0 is None:
                trace0 = c*np.exp(-2*field*TIMES)
            assert max(abs(trace0-c*np.exp(-2*field*TIMES))) < 1e-13
            assert max(err, diff) < 2e-12 and bias > 1e-6
            print(dim, labels, side, len(adj), field,
                  *(format(z, ".12g") for z in (c[0], c[-1], integral, err, diff, bias)))
    print("max_abs_time_error=%.12g max_abs_integral_error=%.12g min_control_bias=%.12g" %
          (worst_time, worst_integral, smallest_bias))
    print("PASS first two derivatives at mu=0 and full time shift by exp(2*mu*u)")
    print("PASS Z8 vacuum-to-pair trace summand and integrated weight in both representations")
