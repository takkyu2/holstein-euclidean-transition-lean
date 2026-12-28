"""Exact finite sums on a cycle with signs and one edge across the cycle."""
from fractions import Fraction as F
from functools import cache

n = 7
omega = (1 << n) - 1
p = F(1, 10**15)
r = F(1, 100000)
assert 256 * p <= r / 10**7


def subsets(a):
    b = a
    while b:
        yield b
        b = (b - 1) & a
    yield 0


@cache
def halo(s):
    mask = s | ((s << 1 | s >> (n - 1)) & omega) | (s >> 1 | (s & 1) << (n - 1))
    return mask | ((s & 1) << 3) | ((s & 8) >> 3)


@cache
def weight(s, kind):
    value = F(1)
    while s:
        q = s & -s
        while q != (u := s & halo(q)):
            q = u
        a = p ** q.bit_count()
        b = a * F((q*31+7) % 17 - 8, 11)
        value *= (b, -a, a+b)[kind]
        s ^= q
    return value


@cache
def z(a, kind):
    return sum(weight(s, kind) for s in subsets(a))


count = 0
worst = F(0)
for a in subsets(omega):
    tokens = {s: weight(s, 2)*z(a & ~halo(s), 1) for s in subsets(a)}
    assert min(tokens.values()) > 0
    assert z(a, 0) == sum(tokens.values())
    for b in subsets(a):
        count += 1
        if b:
            ratio = sum(w for q,w in tokens.items() if q & b == b) / z(a, 0)
            assert ratio <= r**b.bit_count()
            worst = max(worst, ratio / p**b.bit_count())
print("cycle plus chord; sites", n, "p", p, "r", r)
print("domains", 2**n, "domain and subset pairs", count)
print("max P(B contained in Q)/p^|B|", format(float(worst), ".12g"))
print("exact equality, positivity and sparse bound passed")
