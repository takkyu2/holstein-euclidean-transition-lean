"""Bare four-orbital CAR on two electron sites. Explicit oscillator resolvent."""
import math
import numpy as np

seed = 20261227
rng = np.random.default_rng(seed)
trials = 512
k = 24
delta = np.exp(2.)
J = np.exp(-2.)*(1.-np.exp(-2.))/2


def c(i):
    out = np.zeros((16,16))
    for x in range(16):
        if (x >> i) & 1:
            out[x ^ (1 << i),x] = (-1)**(x % (1 << i)).bit_count()
    return out


def vac(s):
    return np.array([np.exp(-0.5)*s**n/math.sqrt(math.factorial(n)) for n in range(k+1)])


def ion_resolvent():
    o = np.arange(k+1)
    return 1. / ((o[:,None]+o[None,:]+1.).ravel())


def bloch(z,r):
    return np.array([[1-z, r], [r, 1+z]])/2


def spin():
    a, b = (rng.uniform(-1.,1.),rng.uniform(0.,1.))
    return a, math.sqrt(1.-a*a)*b


bare = sum(c(i+2).T @ c(i) for i in (0,1))
incoming = bare[:,[0,3,12,15]]
reverse = bare.T[:,[0,3,12,15]]
plus = np.einsum("ij,k->ikj",incoming,np.kron(vac(-1.),vac(1.)))
minus = np.einsum("ij,k->ikj",reverse,np.kron(vac(1.),vac(-1.)))
res = ion_resolvent()
kernels = [np.einsum("abi,b,abj->ij",i,res,j) for i in (plus,minus) for j in (plus,minus)]
largest = 0.
imaginary = 0.
for trial in range(trials):
    a = rng.uniform(-20.,20.)
    u = np.exp(0.5j*a)
    w = kernels[0] + u.conjugate()**2*kernels[1] + u**2*kernels[2] + kernels[3]
    p,q = (spin(),spin()), (spin(),spin())
    total = 0.
    formula = 0.
    for left,right in zip(p,reversed(q)):
        rho = np.kron(bloch(*right),bloch(*left))
        total += np.trace(rho @ w) / J
        formula += delta*(1-left[0]*right[0])+left[1]*right[1]*math.cos(a)
    largest = max(largest, abs(total-formula))
    imaginary = max(imaginary,abs(total.imag))
print("NumPy",np.__version__,"seed",seed,"trials",trials,"max occupation",k)
print("per c, max absolute residual",largest,"max imaginary",imaginary)
assert largest < 2.e-12 and imaginary < 1.e-13
