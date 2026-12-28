"""Independent finite sums for mark sharing, collisions and signed contractions."""
import cmath
from itertools import product
from math import comb, prod, sqrt
from random import Random

seed = 45261226
rng = Random(seed)


def rnd():
    return complex(rng.uniform(-1, 1), rng.uniform(-1, 1))


def mean(values):
    a = tuple(values)
    return sum(a) / len(a)


def signed(m):
    w, f, g = ({p: rnd() for p in product(range(m), repeat=2)} for _ in range(3))
    direct = sum(w[p] * f[p] * g[p] for p in w) / m
    diag = mean(w[p] * f[p] * g[p] for p in w if p[0] == p[1])
    b = sqrt(m-1)
    off = mean(w[p] * (b*f[p]) * (b*g[p]) for p in w if p[0] != p[1])
    return abs(direct - (diag + off))


def label(m, k, pin):
    phases = [cmath.exp(rng.random() * 6j) for _ in range(k+2)]
    def word(x):
        return phases[len(set(x))]
    average = mean(word(x) for x in product(range(m), repeat=k+pin))
    labels = tuple((0,)*pin + x for x in product(range(m), repeat=k))
    hits = mean(int(len(set(x)) < len(x)) for x in labels)
    l2 = mean(abs(word(x)-average)**2 for x in labels)
    upper = comb(k+pin, 2) / m
    assert hits <= upper + 1e-14 and l2 <= 8*upper + 1e-14
    return hits, l2, upper


def signed_cycle(n, m):
    f = [{p: rnd() for p in product(range(m), repeat=2)} for _ in range(n)]
    q = mean(rnd() * prod(a[x[i-1], x[i]] for i, a in enumerate(f))
             for x in product(range(m), repeat=n))
    b = prod(sqrt(mean(abs(value)**2 for value in a.values())) for a in f)
    assert abs(q) <= b + 1e-14
    return abs(q), b


print("seed", seed)
error = max(signed(m) for m in range(2, 25) for _ in range(8))
print("max complex error over 184 signed inputs", error)
assert error < 1e-13
print("m k pinned collision variance bound-on-collision")
for m in (2, 3, 7, 11, 19):
    for k in (0, 1, 2, 3):
        for pin in (0, 1):
            print(m, k, pin, *label(m, k, pin))
print("signed cycles: length labels magnitude rms-product")
for n in (3, 4, 5, 7):
    print(n, 3, *signed_cycle(n, 3))
# Fixing the same label at both endpoints is essential even at large m.
for m in (2, 4, 8, 16, 32):
    signs = [(-1)**i for i in range(m)]
    shared = mean(x*x for x in signs)
    independent = mean(x*y for x,y in product(signs, repeat=2))
    assert (shared, independent) == (1, 0)
print("equal-sign counterexample, m=2,4,8,16,32: shared=1 independent=0")
