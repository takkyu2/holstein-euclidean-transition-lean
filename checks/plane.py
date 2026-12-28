"""Two diagnostics for the relative planar dipole estimate.

Deterministic. The first uses a free Gaussian energy, the second a four-angle
grid on the inactive sites. Neither is a calculation of the phase diagram.
"""
import argparse
import itertools
import math
import platform

import numpy as np


def geometry(L):
    sites = np.indices((L, L)).reshape(2, -1).T
    indices = np.arange(L * L).reshape(L, L)
    edges = [(i, j, a) for a in range(2)
             for i, j in enumerate(np.roll(indices, -1, axis=a).ravel())]
    return sites, edges


def resistance_fft(L):
    # Torus Green function with the constant Fourier mode omitted.
    s = 4 * np.sin(np.pi * np.arange(L) / L) ** 2
    eigen = s[:, None] + s[None, :]
    eigen[0, 0] = 1
    weight = 1 / eigen
    weight[0, 0] = 0
    green = np.fft.ifft2(weight).real
    return 2 * (green[0, 0] - green)


def poisson(displacements, k, N):
    # A dual Gaussian sum, independently in each coordinate.
    integers = np.arange(-N, N + 1)
    z = np.exp(-(integers ** 2) / (2 * k)).sum()
    a = np.exp(-((displacements[:, :, None] - integers) ** 2) / (2 * k))
    return np.prod(a.sum(axis=2) / z, axis=1)


def harmonic_test(L, ks, N):
    sites, edges = geometry(L)
    grad = np.zeros((len(edges), len(sites)))
    seam = np.zeros((len(edges), 2))
    for e, (i, j, a) in enumerate(edges):
        grad[e, i] = 1
        grad[e, j] = -1
        if sites[i, a] == 0:
            seam[e, a] = 2 * math.pi
    # Pin the last site, integrate out the others by completing the square.
    B = grad[:, :-1]
    laplacian = B.T @ B
    f = np.linalg.solve(laplacian, B.T @ seam)
    residual = seam - B @ f
    f = np.vstack((f, np.zeros(2)))
    green = np.pad(np.linalg.inv(laplacian), ((0, 1), (0, 1)))
    x = L + 1
    R = green[x, x] + np.diag(green) - 2 * green[x]
    delta = sites - sites[x]
    R_fft = resistance_fft(L)[tuple((delta % L).T)]
    assert np.max(np.abs(R - R_fft)) < 5e-13
    # Test the sign on individual sectors. Summing +/- sectors alone is blind to it.
    w = np.array(list(itertools.product(range(-N, N + 1), repeat=2)))
    phase = np.exp(1j * ((f - f[x]) @ w.T))
    label = np.exp((2j * math.pi / L) * (delta @ w.T))
    err_phase = np.max(np.abs(phase - label))
    assert err_phase < 5e-12 and np.max(np.abs(phase - label.conjugate())) > 1
    price = np.sum((residual @ w.T) ** 2, axis=0) / 2
    exact = (2 * math.pi ** 2) * np.sum(w ** 2, axis=1)
    assert np.max(np.abs(price - exact) / (1 + exact)) < 2e-13
    for k in ks:
        sectors = np.exp(-k * price)
        direct = np.exp(-R / (2 * k)) * (phase @ sectors) / sectors.sum()
        dual = np.exp(-R_fft / (2 * k)) * poisson(delta / L, k, N)
        err = np.max(np.abs(direct / dual - 1))
        omit = np.max(np.abs(np.exp(-R / (2 * k)) / dual - 1))
        print(f"L={L:2} k={k:g} phase_err={err_phase:.3e} "
              f"relative_err={err:.3e} zero_only_relative_err={omit:.8g}")
        assert err < 5e-12
        if k == 0.125:
            assert omit > 0.5


def inactive_test():
    # C is the set on which the initial integrand does not depend.
    # Condition on every other angle. Only bonds internal to C are added.
    L = 8
    sites, edges = geometry(L)
    def index(i, j):
        return i * L + j

    C = [index(7, 0), index(0, 0), index(0, 1), index(4, 4), index(5, 4)]
    X = set(C) | {index(4, 5)}
    links = [(i, j) for i, j, _ in edges if i in C and j in C]
    assert len(links) == 3
    reach = np.eye(L * L, dtype=bool)
    for x in X:
        star = {x}
        for i, j, _ in edges:
            if i == x or j == x:
                star.update((i, j))
        reach[np.ix_(sorted(star), sorted(star))] = True
    for i in range(L * L):
        reach |= reach[:, i:i+1] & reach[i:i+1, :]

    n = 4 ** len(C)
    a = np.tile((sites[:, 0] + 3 * sites[:, 1]) % 4, (n, 1))
    a[:, C] = list(itertools.product(range(4), repeat=len(C)))
    # 2 exp((log 2) cos theta) on four angles. Use integers throughout.
    cosine = np.array([1, 0, -1, 0], dtype=np.int64)
    factors = np.array([4, 2, 1, 2], dtype=np.int64)
    w = np.ones(n, dtype=np.int64)
    for i, j in links:
        w *= factors[(a[:, i] - a[:, j]) % 4]
    c, s = cosine[a], cosine[(a - 1) % 4]

    def unnormalized(weights):
        return (c.T * weights) @ c + (s.T * weights) @ s

    base = unnormalized(np.ones_like(w))
    change = n * unnormalized(w) - w.sum() * base
    assert np.all(change[~reach] == 0)
    assert np.max(np.abs(change)) <= 2 * n * w.sum()
    assert np.max(np.abs(change[reach])) > 0
    hit = np.array([i in C for i in range(len(sites))])
    tested = ~reach & (hit[:, None] | hit[None, :])
    assert np.all(base[tested] == 0) and tested.any()
    # Deliberately add one forbidden bond across two different components.
    i, j = C[1], C[3]
    assert not reach[i, j]
    other = w * factors[(a[:, i] - a[:, j]) % 4]
    bad = n * unnormalized(other) - other.sum() * base
    assert abs(bad[i, j]) > n * other.sum() // 4
    print(f"clock L={L} configurations={n} inside_edges={len(links)} "
          f"ordered_disconnected={np.count_nonzero(~reach)} "
          f"touching_free={np.count_nonzero(tested)} exact_errors=0")
    print("forbidden bridge correlation change",
          f"{bad[i, j] / (n * other.sum()):.12g}")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--sizes", type=int, nargs="+", default=[4, 6, 10])
    parser.add_argument("--cut", type=int, default=12)
    args = parser.parse_args()
    if args.cut < 10 or not all(3 <= L <= 24 for L in args.sizes):
        parser.error("use cut >= 10 and side lengths between 3 and 24")
    print("python", platform.python_version(), "numpy", np.__version__, "no randomness")
    print("pin=last source=(1,1) all targets, winding and dual cut", args.cut)
    for L in args.sizes:
        harmonic_test(L, (0.125, 0.25, 1.0), args.cut)
    k = 0.125
    theta = poisson(np.array([[0.5, 0.5]]), k, args.cut)[0]
    for L in (16, 64, 256, 1024):
        R = resistance_fft(L)[L // 2, L // 2]
        zero = math.exp(-R / (2 * k))
        print(f"opposite L={L:4} k={k:g} full={theta * zero:.9g} "
              f"absolute_omission={(1 - theta) * zero:.9g} relative_omission={1/theta-1:.9g}")
    inactive_test()


if __name__ == "__main__":
    main()
