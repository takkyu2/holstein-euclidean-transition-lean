"""Independent tests of the normalized split-graph cut. No random choices.

One complex diagonal probe per spinless CAR mode. The first check uses
direct Fock matrices. Larger checks use the exact Gaussian trace after
a particle-hole change of variables. This is a finite algebra check,
not a simulation of the ordered Holstein system.
"""
from itertools import product
from functools import lru_cache

import numpy as np
from scipy.linalg import eigh
import scipy


T = 0.47


def onsite(x):
    return 0.19 * np.sin(1.32 * x + .71)


def mark(x):
    return 0.14 * np.cos(.56 * x) + .36j * np.sin(.41 * x + .29)


def canonical(H, z):
    energies, v = eigh(H)
    kernel = (v * np.exp(energies)) @ v.T
    return np.linalg.det(np.eye(len(z)) + np.exp(z[:, None]) * kernel)


def side(x, edges, ports):
    x = np.asarray(x)
    h = np.diag(onsite(x))
    for i, j in edges:
        h[i, j] += T
        h[j, i] += T
    u = mark(x)
    return h, u, 1 / np.prod(1 + np.exp(h.diagonal() + u)), ports


def analytic(a, b, left, right):
    h, v, c, p = a
    k, w, d, q = b
    # The left-hand insertion has already been conjugated.
    if not left:
        v, c = v.conj(), c.conjugate()
    if right:
        w, d = w.conj(), d.conjugate()
    cross = np.zeros((len(h), len(k)))
    for i, j in zip(p, q, strict=True):
        cross[i, j] += T
    if left == right:
        # Holes in the second copy restore a number-preserving generator.
        # A phase depending on one bank's particle count removes the
        # extra Jordan-Wigner sign. It commutes with a diagonal probe.
        d *= np.exp(k.trace() + w.sum())
        k, w = -k.T, -w
    return c * d * canonical(np.block([[h, cross], [cross.T, k]]), np.r_[v, w])


def matrices(a, left):
    h, v, c, p = a
    n = len(h)
    size = 1 << n
    bit = [1 << j for j in range(n)]
    parity = np.diag([(-1.)**m.bit_count() for m in range(size)])
    leg = np.zeros((n, size, size))
    for j, u in enumerate(bit):
        for m in range(size):
            if u & m:
                leg[j, m ^ u, m] = (-1.)**((u - 1) & m).bit_count()
    F = np.array([c * np.exp(sum(v[i] for i in range(n) if bit[i] & m))
                  for m in range(size)])
    arms = [(leg[i].T @ parity if left else leg[i]) for i in p]
    G = sum(h[i, j] * (leg[i].T @ leg[j]) for i, j in zip(*h.nonzero()))
    return G, F.conj() if left else F, arms


def exact(a, b, left, right):
    X, v, p = matrices(a, left)
    Y, w, q = matrices(b, right)
    G = np.kron(X, np.eye(len(w))) + np.kron(np.eye(len(v)), Y)
    for x, y in zip(p, q, strict=True):
        block = np.kron(x, y)
        G += T * (block + block.T)
    energies, u = eigh(G)
    return np.kron(v.conj(), w) @ ((u * u) @ np.exp(energies))


def compare():
    err = 0.
    count = 0
    # Three coincident ports and a second distinct pair. The two
    # copies use different dimensions and different internal edges.
    a = side([7, 11, 19], [(0, 1), (1, 2)], [0, 0, 2, 0])
    b = side([0, 3, 4, 6], [(0, 2), (1, 2)], [2, 2, 1, 2])
    for x, y in product([a, b], repeat=2):
        for l, r in [(True, False), (False, False), (True, True)]:
            e = abs(exact(x, y, l, r) - analytic(x, y, l, r))
            err = max(err, e)
            count += 1
    print('occupation vs determinant:', count, 'max residual', f'{err:.6g}')
    assert err < 5.e-11


def periodic(d):
    points = list(product(range(4), repeat=d))
    vertices = set(range(len(points)))

    def translate(i, k):
        x = list(points[i])
        x[k] = (x[k] + 1) % 4
        return points.index(tuple(x))

    edges = [(i, translate(i, k)) for i in sorted(vertices) for k in range(d)]
    centers = [0, points.index((2, 2) + (0,) * (d - 2))]
    R = set(centers)
    even = {i for i, coord in enumerate(points) if sum(coord) % 2 == 0}
    left = even - R
    right = vertices - left
    assert R <= even
    spokes = {s: {s} | {y for e in edges if s in e for y in e} for s in centers}
    assert not spokes[0] & spokes[centers[1]]
    Y = [e for e in edges if R.isdisjoint(e)]
    assert all((i in left) ^ (j in left) for i, j in Y)
    split = {min(spokes[s] - {s}) for s in R} | {max(left)}
    A = vertices - (split | R)
    choices = [dict(zip(centers, b)) for b in product((False, True), repeat=2)]

    def labels(active):
        # Splitting is by individual half-edge, with no empty filler sites.
        return [tuple((i, -1 if i in active else r) for i in e)
                for r, e in enumerate(edges)]

    def network(active, region, is_left):
        pins = labels(active)
        ids = sorted({a for e in pins for a in e if a[0] in region}, reverse=is_left)
        internal = [(ids.index(i), ids.index(j)) for i, j in pins if i in ids and j in ids]
        through = [ids.index(k) for e in pins if e[0][0] not in R and e[1][0] not in R
                   for k in e if k in ids]
        return side([i for i, _ in ids], internal, through)

    @lru_cache(None)
    def pair(i, j):
        h, u, c, _ = side([i, j], [(0, 1)], [])
        return c * canonical(h, u)

    D = np.array([pair(*e) for e in edges])
    classical = np.log(np.abs(D)) - 0.014

    def f(active, reduce):
        selected = [r for r, e in enumerate(edges) if not reduce or not active.isdisjoint(e)]
        pins = labels(active)
        ids = sorted({k for r in selected for k in pins[r]})
        internal = [(ids.index(pins[r][0]), ids.index(pins[r][1])) for r in selected]
        h, v, c, _ = side([i for i, _ in ids], internal, [])
        w = c * canonical(h, v)
        return w * np.prod([np.exp(-classical[r]) if edges[r][0] in active else 1 / D[r]
                            for r in selected])

    def norm(b):
        return np.prod([D[r] * np.exp(-classical[r]) for r, e in enumerate(edges)
                        if b.get(e[0], False)])

    a = network(A, left, True)
    fixed = np.prod([np.exp(-classical[r]) if e[0] in A else 1 / D[r]
                     for r, e in enumerate(edges)])
    sides = []
    delta = 0j
    raw_error = 0.
    for b in choices:
        U = A | {i for i in R if b[i]}
        g = network(U, right, False)
        sides.append(g)
        raw = f(U, False)
        rebuilt = fixed * norm(b) * analytic(a, g, True, False)
        raw_error = max(raw_error, abs(raw - rebuilt), abs(raw - f(U, True)))
        delta += (-1)**sum(b.values()) * raw

    isolate = [s for s in sorted(right) if not any(s in z for z in spokes.values())]
    rest = np.prod([analytic(k, k, False, False)
                    for k in [network(A, {s}, False) for s in isolate]])
    left_product = np.prod([analytic(k, k, True, True)
                            for k in [network(A, {s}, True) for s in sorted(left)]])
    lhs = analytic(a, a, True, True)
    err = abs(lhs / left_product - 1)
    tables = {}
    for i in centers:
        blocks = [network(A, spokes[i], False), network(A | {i}, spokes[i], False)]
        tables[i] = np.array([[analytic(x, y, False, False) *
                               norm({i: bool(k)}).conjugate() * norm({i: bool(j)})
                               for j, y in enumerate(blocks)] for k, x in enumerate(blocks)])


    gram = np.zeros((4, 4), dtype=complex)
    for k, b in enumerate(choices):
        for j, c in enumerate(choices):
            e = (norm(b).conjugate() * norm(c) * analytic(sides[k], sides[j], False, False))
            gram[k, j] = e
            product_term = rest * np.prod([tables[i][int(b[i]), int(c[i])] for i in centers])
            err = max(err, abs(e / product_term - 1))
    signs = np.array([1, -1, -1, 1])
    square = signs @ gram @ signs
    reduced = rest * np.prod([np.array([1, -1]) @ z @ np.array([1, -1])
                              for z in tables.values()])
    ratio = (abs(delta)**2 / (abs(fixed)**2 * lhs * square)).real
    eig = np.linalg.eigvalsh(gram)
    print('d', d, 'cells', len(points), 'cut edges', len(Y),
          'raw error', f'{raw_error:.6g}', 'doubled relative error', f'{err:.6g}')
    print('  signed square relative error', f'{abs(reduced/square-1):.6g}',
          'smallest eigenvalue', f'{eig.min():.6g}', 'Schwarz fraction', f'{ratio:.6g}')
    assert raw_error < 2.e-9 and err < 2.e-10 and abs(reduced/square-1) < 1.e-7
    assert eig.min() > 0 and 0 < ratio < 1


if __name__ == '__main__':
    print('NumPy', np.__version__, 'SciPy', scipy.__version__, 'deterministic, no seed')
    compare()
    for dimension in (2, 3):
        periodic(dimension)
