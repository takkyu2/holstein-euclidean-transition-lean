"""Independent checks of normalization, angle sign and twisting.
Finite rings are identity tests, outside the dimensions of Crest.mix.
No random input. All sums and parameters are specified here.
"""
import math
import numpy as np

def bessel(k, n):
    # Power series for exp(-k) I_n(k).
    n = abs(n)
    p = math.exp(-k) * (k/2)**n / math.factorial(n)
    terms = [p]
    for j in range(1, 121):
        p *= (k/2)**2 / (j*(j+n))
        terms.append(p)
    return math.fsum(terms)

def solve(L, r, k, hole, N=128):
    # Direct product of integral kernels. Orient the bond from i to i+1.
    x = (2*math.pi/N)*np.arange(N)
    t = x[:, None] - x[None, :]
    K = np.exp(k*(np.cos(t)-1))/N
    V = -k*np.sin(t)
    W = V**2-k*np.cos(t)
    Z, J, H = np.eye(N), np.zeros_like(K), np.zeros_like(K)
    for i in range(L):
        T = K if i != hole else np.full_like(K, 1/N)
        B = T*V/L if i != hole else np.zeros_like(T)
        C = T*W/L**2 if i != hole else np.zeros_like(T)
        Z, J, H = Z@T, J@T+Z@B, H@T+2*J@B+Z@C
        if i+1 == r:
            left = Z.copy()
            right = np.eye(N)
        if i >= r:
            right = right @ T
    z = np.trace(Z)
    direct = np.array([z, (np.cos(t)*left*right.T).sum()/z,
                       L*((np.trace(J)/z)**2-np.trace(H)/z)])
    # Winding representation in a gauge with all twist at one edge.
    b = {n:bessel(k,n) for n in range(-65,66)}
    def product(n, offset):
        return math.prod((b[m] if i != hole else float(m==0))
                         for i in range(L) for m in [n+offset*(i<r)])
    ns = range(-64,65)
    z0 = math.fsum(product(n,0) for n in ns)
    exact = np.array([z0,math.fsum(product(n,1) for n in ns)/z0,
                      L*math.fsum(n*n*product(n,0) for n in ns)/z0])
    diff = np.max(np.abs(exact-direct)/np.maximum(1e-10, np.maximum([0,1,1], np.abs(exact))))
    assert diff < 2.e-12
    print(f"L={L} r={r} k={k:2} vacant={hole!s:4} Z={z:.12g} "
          f"cos={direct[1]:.12g} stiffness={direct[2]:.12g} error={diff:.3g}")

print("numpy", np.__version__, "angles=128 Fourier=64 series_terms=121")
for k in (4, 12, 24):
    for hole in (None, 0, 3):
        solve(5, 2, k, hole)
# Compare the unfolded vacant mass with signed center integration.
x = (2*np.arange(1536)/1536-1)*math.pi
for k in (8., 27., 256., 4096.):
    err = []
    for t in (-20., -math.pi, -1., 0., math.pi, 9.):
        a = math.fsum(np.exp(-k/2*(t-s*x-2*math.pi*n)**2).mean()
                      for n in range(-6,7) for s in (-1,1))
        err.append(abs(2*math.pi*a/(2*math.sqrt(2*math.pi/k))-1))
    print("k", k, "vacant mass relative error", f"{max(err):.3g}")
    assert max(err) < 1.e-12
