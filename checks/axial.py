"""Check signed marks against the physical occupations, independently of the mask formulas."""
import numpy as np
from math import pi, exp
import period as P

I, J, K, spec = P.kernels()
dials = 2 * P.N
angle = np.arange(dials) * pi/P.N
scale = (P.x-P.y)/2

print(f"d=1 L=3 m=1 K=0 t={P.t} beta={P.beta} h={P.h} N={P.N} wc={scale}")
for ell in (-.62, 0., .42):
    u = ell / P.jump
    F, w = P.single(I, J, u, axial=True)
    G = F*w[:, None]
    T = np.einsum("ijk,ai,bj,ck->abc", K, G, G, G, optimize=True)
    mark = np.repeat([scale, -scale, 0], dials)
    phase = np.tile(np.exp(1j*angle), 3)
    z = T.sum()
    axial = np.einsum("abc,a,b->", T, mark, mark)
    pair = (exp(-2)*P.b/2)**2 * np.einsum("abc,a,b->", T, phase, phase.conj())
    direct, zz, raw = 0., 0., 0.
    for q, states, H in P.sectors():
        lam, V = np.linalg.eigh(H)
        W = (V*np.exp(-P.beta*lam+u*q))@V.T
        direct += np.trace(W)
        ranks = {s:i for i,s in enumerate(states)}
        for col,s in enumerate(states):
            n = [(s >> (2*v) & 3).bit_count() for v in range(4)]
            zz += (n[0]-n[1])*(n[2]-n[3])*W[col,col]/4
            for start in (2, 3):
                for end in (0, 1):
                    v, g = 3 << (2*start), 3 << (2*end)
                    if (s & v) == v and (s & g) == 0:
                        raw += W[col,ranks[s ^ v ^ g]]*exp(-4)/4
    errors = np.array([abs(z-direct),abs(axial-zz),abs(pair-raw)])/direct
    print(f"ell={ell:+.2f} Z={direct:.12g} charge={zz/direct:.12g} bare_pair={raw/direct:.12g}")
    print("absolute errors in traces / Z", *(format(e,'.5e') for e in errors))
    assert np.max(errors) < 1.e-11
