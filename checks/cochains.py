"""Integral cochains, in lexicographic arrays. Exact integer identities."""
import numpy as np

SEED = 451207
g = np.random.default_rng(SEED)
print('numpy',np.__version__, 'seed', SEED)

def D(f,i):
    return f - np.roll(f,-1,axis=i)

def H(f,i):
    return f - f.cumsum(axis=i)

def curl(v):
    return np.array([[D(w,j) - D(z,i) for j,z in enumerate(v)]
                     for i,w in enumerate(v)])

def solve(q):
    d = len(q)
    v = np.zeros_like(q[0])
    for k in range(d):
        b = np.array([H(q[i,k],k) for i in range(d)])
        v += b
        q = q - curl(b)
    assert not np.any(q)
    return v

def norm2(v):
    return int(np.sum(v*v))

for d in (2,3):
    for L in (5,6,11,12):
        shape = (L,)*d
        ci = np.indices(shape)
        z = ((L-1),)*d
        least = 1.0e30
        for it in range(64):
            v = g.integers(-4,5,size=(d,)+shape)
            local = it % 2 == 0
            if local:
                # Apply a random global gradient after making a local cochain.
                v[:,ci.min(axis=0) < L-2] = 0
                u = g.integers(-1000,1001,size=shape)
                for i in range(d):
                    v[i] += D(u,i)
            q = curl(v)
            rep = solve(q)
            assert np.array_equal(q,curl(rep))
            if local:
                assert not np.any(rep[:,ci.min(axis=0) < L-3])
            flat = v - rep
            for i in range(d):
                n = flat[i].sum(axis=i)
                assert np.all(n == n.min())
                flat[i][ci[i] == 0] -= n.min()
            u = np.zeros(shape,dtype=np.int64)
            for i in range(d):
                u += H(flat[i] - D(u,i),i)
            assert np.array_equal(flat,np.array([D(u,i) for i in range(d)]))
            # Orthogonal projection by a separate FFT calculation.
            sym = 1-np.exp(2j*np.pi*ci/L)
            coeff = np.fft.fftn(rep,axes=tuple(range(1,d+1)))
            lap = (abs(sym)**2).sum(axis=0)
            lap[(0,)*d] = 1.
            pr = coeff - sym*(np.conj(sym)*coeff).sum(axis=0)/lap
            pr[(slice(None),)+(0,)*d] = 0
            en = (2*np.pi)**2*(abs(pr)**2).sum()/(L**d)
            mass = np.abs(q).sum()
            assert mass <= 9*en + 1e-7
            if mass:
                least = min(least,en/mass)
        print(f"d={d} L={L} trials=64 compact=32 min energy/mass={least:.8f}")
print("512 curl and period reconstructions exact")
