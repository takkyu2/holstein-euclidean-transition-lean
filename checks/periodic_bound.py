"""Exact enumeration of arbitrary color pins on a small periodic angular model."""
from itertools import product
from math import log
import numpy as np

L = 3
V = L * L
edges = np.array([(i, j) for i in range(V)
                  for j in ((i // L) * L + (i + 1) % L, (i + L) % V)])
tail, head = edges.T
tags = np.array(list(product(range(3), repeat=V)), dtype=np.int32)
# Color 2 is S. Summing angles depends on the S sites only.
angles = np.array(list(product([-1, 1], repeat=V)), dtype=np.int32)
hot = angles == 1
unused = (angles[:, tail] != angles[:, head]).astype(np.int32)
heated = (hot[:, tail] & hot[:, head]).astype(np.int32)
weights = 2 ** np.arange(V)[::-1]
code = (tags == 2) @ weights
ca, cb = tags[:, tail], tags[:, head]
base = ((ca != cb) * (1 + ((ca == 2) | (cb == 2)).astype(np.int32))).sum(1)
# Constant and three-site terms of f, no rotation dependence.
triple = (tags[:, np.arange(V)] == tags[:, head[::2]]) & (tags != tags[:, head[1::2]])
correction = 0.02 * triple.sum(1)
partial = np.indices((4,) * V, dtype=np.int32).reshape(V, -1).T
a, b = partial[:, tail], partial[:, head]
seams = ((a != b) & (a < 3) & (b < 3)).sum(1)
has_pin = seams > 0
print("L=3 d=2  colors=3  angles=2  max-errors in log weight")
print(f"complete={len(tags)} partial={len(partial)} with disagreements={has_pin.sum()}")
for K, delta in [(4.0, 0.001), (15000.0, 1.e-12)]:
    # K and 2K are the endpoint costs, R=2K, eta=0.02.
    kappa = K - 4 * (2 * K) * delta - 4 * 0.02
    tab = np.logaddexp.reduce(-2 * K * (heated @ unused.T), axis=1)
    for bias in [-0.5, log(2.0) * 8 / 9, 1.5]:
        vals = tab[code] - K * base + correction + bias * (tags == 2).sum(1)
        total = np.logaddexp.reduce(vals)
        table = np.full((4,) * V, -np.inf)
        table[(slice(0, 3),) * V] = vals.reshape((3,) * V)
        for i in range(V):
            layers = np.moveaxis(table, i, 0)
            layers[3] = np.logaddexp.reduce(layers[:3], axis=0)
        assert abs(table.flat[-1] - total) < 1.e-10
        scores = (table.ravel()[has_pin] - total) / seams[has_pin]
        worst = -np.max(scores)
        assert worst >= kappa - 1.e-9
        print(f"K={K:7.1f} bias={bias: .8f} rate={kappa:.7f} min_loss_per_edge={worst:.9f}")
