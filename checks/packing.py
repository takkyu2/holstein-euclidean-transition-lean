"""Check the torus packing and tensor signs by explicit single-mode CAR moves."""

import itertools
import random


def cells(d, L):
    return list(itertools.product(range(L), repeat=d))


def shore(d, m, L):
    return [(x, i) for x in cells(d, L) for i in range(m)]


def neighbors(x, j, m, L):
    yield from ((x, i) for i in range(m))
    for a, r in itertools.product(range(len(x)), (-1, 1)):
        y = list(x)
        y[a] = (x[a] + r) % L
        yield (tuple(y), j)


def packing(d, m, ell, L, seed):
    rng = random.Random(seed)
    blocks = cells(d, L // ell)
    large, small = shore(d, m, L), shore(d, m, ell)
    D = m + 2 * d
    ports = {x: list(neighbors(*x, m, L)) for x in large}
    assert all(len(set(l)) == len(l) == D for l in ports.values())
    assert all(i in ports[j] for i in large for j in ports[i])

    def place(b, v):
        x, j = v
        return tuple(ell * i + k for i, k in zip(b, x)), j

    matches, cuts, hops = 0, 0, []
    for b in blocks:
        for v in small:
            p = place(b, v)
            for k, w in enumerate(neighbors(*v, m, ell)):
                q = place(b, w)
                if ports[p][k] == q:
                    matches += 1
                else:
                    assert q not in ports[p] and k >= m
                    cuts += 1
                hops.append((p, q))
    assert len(set(hops)) == len(hops) == len(blocks) * len(small) * D
    assert cuts == len(blocks) * 2 * d * m * ell ** (d - 1)
    assert matches + cuts == len(hops)
    # The CAR order within each block is unrelated to the ambient order.
    rng.shuffle(large)
    rng.shuffle(small)
    rng.shuffle(blocks)

    def modes(l):
        return [(a, v, u) for a in (0, 1) for v in (l if a == 0 else reversed(l))
                for u in (0, 1)]

    full = modes(large)
    block = [(a, place(b, v), u) for b in blocks for a, v, u in modes(small)]
    free = set(full) - set(block)
    assert len(free) == 4 * (len(large) - len(small) * len(blocks))
    index = [{v: j for j, v in enumerate(l)} for l in (block, full)]
    # Direct parity of the permutation of the *occupied electron modes*.
    position = [index[1][z] for z in block]
    previous = [sum(1 << i for i in range(j) if position[i] > p)
                for j, p in enumerate(position)]

    def parity(state):
        inv = 0
        while state:
            j = state.bit_length() - 1
            inv += (previous[j] & state).bit_count()
            state ^= 1 << j
        return (-1) ** (inv % 2)

    def move(state, u, v):
        assert (state >> u) & 1 and not (state >> v) & 1
        before = (state & ((1 << u) - 1)).bit_count()
        state ^= 1 << u
        before += (state & ((1 << v) - 1)).bit_count()
        return (-1) ** (before % 2), state | (1 << v)

    flips = same = 0
    for _ in range(5):
        occ = {s for s in block if rng.getrandbits(1)}
        state = [sum(1 << ranks[v] for v in occ) for ranks in index]
        initial = parity(state[0])
        for a, b in rng.sample(hops, min(len(hops), 200)):
            for u in (0, 1):
                x, y = (0, a, u), (1, b, u)
                if (x in occ) == (y in occ):
                    continue
                if y in occ:
                    x, y = y, x
                (sg, new), (ref, _) = [move(s, r[x], r[y]) for s, r in zip(state, index)]
                assert sg == ref * parity(new) * initial
                flips += int(sg != ref)
                same += int(sg == ref)
    assert min(flips, same) > 0
    print(f"d={d} m={m} ell={ell} L={L} V={2*len(large)} blocks={len(blocks)} "
          f"leftover_sites={len(free)//2} matched={matches} redirected={cuts} "
          f"CAR_same={same} CAR_reversed={flips}")


if __name__ == "__main__":
    for args in ((3, 2, 3, 7), (3, 1, 4, 8), (2, 5, 3, 10)):
        packing(*args, seed=20261226)
