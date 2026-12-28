"""Exhaust the height orbits on tori and keep signed paths as formal edge sums."""
from collections import Counter
from itertools import product

# Positive and negative unit steps are numbered from 1. A missing axis
# is the identity with zero cost, as in the proof of the potential lemma.
upper = {1: (1,), 2: (2,), 3: (2,), 4: (3,), 5: (3, -2, 1), 6: (3,), 7: (3,)}
lower = {2: (-2, 1), 4: (-3, 2), 5: (-3, 2), 6: (-3, 1)}


def check(length, dim):
    weights = (1, 3, 7)[:dim]

    def height(x, shift=0):
        return (80 * shift + sum(a * b for a, b in zip(weights, x))) % length

    def step(x, i, sign):
        return x[:i] + ((x[i] + sign) % length,) + x[i+1:]

    def path(x):
        n = height(x)
        terms = Counter()
        for k in lower.get(n, upper.get(length - n, ())):
            i = abs(k) - 1
            if i >= dim:
                continue
            sign = 1 if k > 0 else -1
            y = step(x, i, sign)
            terms[(x if k > 0 else y, i)] += sign
            x = y
        return x, terms

    def component(x):
        # Build the same-colour subgraph from the colouring alone.
        seen, stack, edges = {x}, [x], 0
        while stack:
            z = stack.pop()
            for i, sign in product(range(dim), (-1, 1)):
                y = step(z, i, sign)
                if (height(z) - height(y)) % 2:
                    continue
                edges += (sign > 0)
                if y not in seen:
                    stack.append(y)
                    seen.add(y)
                    assert len(seen) <= 8
        assert edges == len(seen) - 1
        return len(seen)

    counts, crossed = Counter(), 0
    # Translations of height zero act transitively on each level and
    # just relabel the variables of the formal signed sums.
    for n in range(length):
        x = (n,) + (0,) * (dim - 1)
        counts[component(x)] += 1
        assert sum(not (32 <= height(x, s) < length - 32) for s in range(6)) <= 1
        rx, px = path(x)
        if 32 <= height(rx) < length - 32:
            assert rx == x
        for i in range(dim):
            y = step(x, i, 1)
            if (height(x) - height(y)) % 2:
                continue
            crossed += 1
            ry, py = path(y)
            assert rx == ry
            diff = px.copy()
            diff.subtract(py)
            assert diff == Counter({(x, i): 1})
    assert crossed == (length % 2) * sum(weights)
    print(f"d={dim} L={length} crossed={crossed} size_to_levels={dict(sorted(counts.items()))}")


def flat_cycle(length):
    # A tempting coordinate-wise parity cut leaves a monochromatic square.
    square = [(0, 0), (length-1, 0), (length-1, length-1), (0, length-1)]
    assert all(sum(x) % 2 == 0 for x in square)
    print(f"d=2 L={length} coordinate_parity=monochromatic_square")


if __name__ == "__main__":
    for d, period in product((2, 3), (600, 601, 602, 603, 997, 1024, 10001)):
        check(period, d)
    flat_cycle(601)
    print("PASS exact edge coefficients, forest, band separation and safe representatives")
