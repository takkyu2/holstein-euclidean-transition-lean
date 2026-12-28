"""Gauge identity and trace check on a 2D Z8 torus, one up and one down electron."""
from math import exp
import numpy as np
from scipy.linalg import expm, eigvalsh

# Spin-major order in the sector c†_(x,up) c†_(y,down)|vac>.
L, m, K = 3, 1, 0
t, beta = .28, 2.75
n = 2*m*L*L
site = lambda a,b,c: ((a%L)*L+(b%L))*2+c
edges = [(site(i,j,0),site(i+p,j+q,1))
         for i in range(L) for j in range(L)
         for p,q in ((0,0),(1,0),(-1,0),(0,1),(0,-1))]
assert len(set(edges)) == L*L*5
coords = np.array([(i,j) for i in range(L) for j in range(L) for b in range(2)])
distance = np.max(np.minimum(coords,L-coords),axis=1)
I = np.eye(n)
U = np.diag((1-I).flatten())  # each unpaired electron costs 1/2
F = np.zeros_like(U)
i, j = site(0,0,0), site(1,1,1)
F[(n+1)*i,(n+1)*j] = exp(-4)


def generator(f):
    hopping = np.zeros((n,n))
    for x,y in edges:
        hopping[x,y] = exp(f[x]-f[y]-1)
        hopping[y,x] = exp(f[y]-f[x]-1)
    return beta*(t*(np.kron(hopping,I)+np.kron(I,hopping))-U)


A = generator(np.zeros(n))
W = expm(A)
Z = np.trace(W)
tr = np.sum(F*W.T)
print(f"L={L} m={m} K={K} t={t} beta={beta} sector_dim={n*n} Z={Z:.12g} bare={tr/Z:.12g}")
for scale in [1/(2+2048*beta*t*m),.05,.4,-.7]:
    f = scale*np.log1p(distance)
    B = generator(f)
    Y = expm(B)
    p = (f[:,None]+f[None,:]).flatten()
    e = np.exp(p[:,None]-p[None,:])
    err = np.max(abs(Y-e*W))/np.max(abs(Y))
    amp = np.sum(F*Y.T)/tr
    assert abs(amp - exp(2*(f[j]-f[i]))) < 1.e-12
    paid = 16*beta*t*sum((f[x]-f[y])**2 for x,y in edges)
    defect = eigvalsh((B+B.T)/2-A,subset_by_index=[n*n-1,n*n-1])[0]
    assert err < 1.e-12 and defect <= paid
    assert abs(tr)*amp <= Z*exp(defect)
    print(f"scale={scale:.8g} amplification={amp:.9g} relative_error={err:.4e} "
          f"top_sym_shift={defect:.6g} upper={paid:.6g}")
for L in (3,4,5,8,9,16,257,512):
    a = np.arange(L)
    a = np.minimum(a,L-a)
    r = np.maximum(a[:,None],a[None,:])
    u = .4
    p = u*np.log1p(r)
    cost = 2*sum(np.sum((p-np.roll(p,1,k))**2) for k in (0,1))
    assert np.all(np.bincount(r.ravel()) <= 8*(np.arange(r.max()+1)+1))
    assert cost <= 128*u**2*(1+np.log1p(r.max()))
    print(f"L={L:3d} shell_cost={cost:.8f} cost/(1+log(1+radius))={cost/(1+np.log1p(r.max())):.7f}")
