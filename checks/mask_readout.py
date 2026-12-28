"""Compare every prescribed color event and pair Fourier readout to direct CAR sectors."""
import numpy as np
from math import pi, exp
import period as P

I, J, K, spec = P.kernels()
dials = 2 * P.N
angle = np.arange(dials) * pi/P.N
# Direct charge masks at m=1. CP and CM require a full and an empty orbital.
def classify(s, v):
    n = (s >> (4*v)) & 15
    return 0 if n == 3 else (1 if n == 12 else 2)


def compare(ell):
    u = ell / P.jump
    F, w = P.single(I, J, u)
    G = F*w[:, None]
    T = np.einsum("ijk,ai,bj,ck->abc", K, G, G, G, optimize=True)
    weights = T.reshape(3, dials, 3, dials, 3, dials).sum(axis=(1, 3, 5))
    phase = np.tile(np.exp(1j*angle), 3)
    pair = ((exp(-2)*P.b/2)**2 *
            np.einsum("abc,a,b->", T, phase, phase.conj(), optimize=True))
    counts = np.zeros_like(weights.real)
    raw = 0.
    for q, states, H in P.sectors():
        lam, V = np.linalg.eigh(H)
        W = (V*np.exp(-P.beta*lam+u*q))@V.T
        ranks = {s:i for i,s in enumerate(states)}
        for col,s in enumerate(states):
            counts[tuple(classify(s,v) for v in range(3))] += W[col,col]
            # Transfer a bare electron pair from cell 1 to cell 0.
            for start in (2, 3):
                for end in (0, 1):
                    v, z = 3 << (2*start), 3 << (2*end)
                    if (s & v) == v and (s & z) == 0:
                        raw += W[col, ranks[s ^ v ^ z]] * exp(-4)/4
    a = np.max(abs(weights-counts))/counts.sum()
    b = abs(pair-raw)/counts.sum()
    print(f"tilt={ell:+.2f} normalized_max_color_error={a:.5e} "
          f"bare_pair={raw/counts.sum():.10g} pair_error={b:.5e}")
    assert max(a,b) < 1.e-11

print("period fixture m=1 d=1 L=3 K=0 N=3. Sweep over all 27 specified colors.")
for l in [-.62, 0., .42]:
    compare(l)
