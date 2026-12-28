"""Spinful two-site test in normal modes. The uniform oscillator factor cancels."""
from itertools import product
from math import exp, sqrt, factorial
import numpy as np

beta, t, mu = 3.5, 0.17, 0.09

def overlap(x, K):
    # Truncated block of a true displacement, not exp of a truncated matrix.
    T = np.zeros((K,K))
    for i in range(K):
        for j in range(i+1):
            T[i,j] = x**(i-j)*sqrt(factorial(i)/factorial(j))/factorial(i-j)
    return T

def sector(a, b, K, moved):
    def occupations(s):
        return tuple((s >> j) & 1 for j in range(4))
    states = [i for i in range(16) if (sum(occupations(i)[::2]), sum(occupations(i)[1::2]))==(a,b)]
    down = np.diag(np.sqrt(np.arange(1.,K)),1)
    N = np.diag(np.arange(K))
    x = down + down.T
    eye = np.eye(K)
    T = np.zeros((len(states)*K,)*2)
    X = np.zeros_like(T)
    Z = np.zeros_like(T)
    Q = {}
    def cell(s):
        i = states.index(s)
        return slice(i*K,(i+1)*K)
    for s in states:
        u,v,w,y = occupations(s)
        f = cell(s)
        q = Q[s] = (u+v-w-y)/sqrt(2.)
        n = a+b-2
        c = (u-.5)*(v-.5)+(w-.5)*(y-.5)+1.5 - mu*n - n*n/2
        T[f,f] = N+c*eye+(-q*q*eye if moved else q*x)
        X[f,f] = (x - 2*q*eye if moved else x)/sqrt(2.)
        Z[f,f] = q/sqrt(2.)*eye
    for s,j in product(states,(0,1)):
        if ((s>>j)&1) and not ((s>>(j+2))&1):
            r = s^(5<<j)
            x = Q[r]-Q[s]
            A = exp(-x*x/2) * overlap(x,K)@overlap(-x,K).T if moved else eye
            T[cell(r),cell(s)] = -t*(-1)**((s>>(j+1))&1)*A
            T[cell(s),cell(r)] = T[cell(r),cell(s)].T
    L,V = np.linalg.eigh(T)
    G = (V*np.exp(-beta*L))@V.T
    return np.array([np.trace(G), (G*(X@X)).sum(),(G*(Z@Z)).sum()])

def trial(K,moved):
    z,x,q = sum(sector(a,b,K,moved) for a,b in product(range(3),repeat=2))
    return np.array([z,x/z,q/z])

print("spinful dimer, U=g=omega=1, beta,t,mu",beta,t,mu)
print("basis modes   trace(uniform factor removed)    X^2        Z^2")
for moved in (False,True):
    for k in (4,8,16,24,32):
        v = trial(k,moved)
        print(f"{'shift' if moved else 'plain'} {k:2d}  "+" ".join(f"{f:.12g}" for f in v))
a = trial(32,False)
u = max(abs(a-trial(32,True)))
print(f"max basis discrepancy at 32 states {u:.5g}")
assert u < 1.e-10 and a[1] > 2*a[2]
