"""Z8 finite-volume current checks. Deterministic, NumPy and SciPy only.
One up and one down at d=2, L=4, m=1 and K=0. Use separate spin
sectors and the compressed Lang-Firsov hopping t/e. Sites are grouped
by cell (x,y) then by sublattice. No random input or extrapolation.
"""
from math import exp
import numpy as np
import scipy
from scipy.linalg import eigh, expm

L, t, beta = 4, .54, 3.5
V = L**2
M = 2*V
I = np.eye(M)
roads = []
for x in range(L):
    for y in range(L):
        v = L*x+y
        roads.extend([(v,L*((x+1)%L)+y), (v,L*x+(y+1)%L)])
n = len(roads)
home = np.zeros((M,M))
for v in range(V):
    home[2*v,2*v+1] = home[2*v+1,2*v] = 1
direct = np.zeros((n,M,M))
for e,(v,w) in enumerate(roads):
    for a in range(2):
        direct[e,2*w+1-a,2*v+a] = 1
assert np.all((home+np.sum(direct+direct.transpose(0,2,1),axis=0)).sum(axis=0) == 5)
B = np.zeros((n,V))
for e,(v,w) in enumerate(roads):
    B[e,v], B[e,w] = -1,1
u = np.arange(n)
U = (u%2==0)/L
seam = U*L*(u//(2*L)==L-1)
transverse = U*np.cos((u//2)%L*2*np.pi/L)
assert np.linalg.norm(B.T@transverse)<1.e-12
test = np.sin(2.2*np.arange(V))
eps = .0025
unit = np.eye(n)
A, C = unit[0], unit[17]
D = -beta*np.diag((1-I).ravel())


def lift(f):
    return (beta*t/np.e)*(np.kron(f,I)+np.kron(I,f))


def generator(x):
    f = np.einsum("a,aij->ij",np.exp(.5j*x),direct)
    g = np.einsum("a,aij->ji",np.exp(-.5j*x),direct)
    return D+lift(home+f+g)


lam,Q = eigh(generator(0*U).real)
weights = np.exp(lam)
z = weights.sum()
w = weights/z
gap = lam[:,None]-lam[None,:]
phi = np.divide(np.expm1(gap),gap,where=(gap!=0.),out=np.ones_like(gap))
phi *= w[None,:]


def response(x):
    d = np.einsum("a,aij->ij",x,direct)
    d2 = np.einsum("a,aij->ij",x*x,direct)
    J = .5*(Q.T@lift(d-d.T)@Q)
    T = .25*(Q.T@lift(d2+d2.T)@Q)
    return np.diagonal(T)@w - np.sum(phi*J*J)


def amplitude(x):
    return np.trace(expm(generator(x)))/z


def cross(x,y):
    return (response(x+y)-response(x-y))/4


print("NumPy",np.__version__,"SciPy",scipy.__version__,"deterministic, no seed")
print("d L m K up down t beta",2,L,1,0,1,1,t,beta)
print("current convention: oriented pair phase, electron half-angle")
gauged = B@test
r = [response(x) for x in (U,seam,transverse,gauged,A,C)]
print("cycle seam transverse gradient edge0 edge17",*(f"{x:.12g}" for x in r))
assert abs(r[0]-r[1])<2.e-11 and abs(r[3])<2.e-11
assert abs(cross(gauged,A))<2.e-11
mixed = cross(A,C)
approx = (amplitude(eps*(A-C))-amplitude(eps*(A+C)))/(2*eps**2)
print("mixed exact numerical error",mixed,approx.real,abs(approx-mixed))
assert abs(approx-mixed)<2.e-8
s = .21-.12j
a, b = amplitude(s*(A-C)),amplitude(s*(A-C+gauged))
print("complex gauge check real imag error",a.real,a.imag,abs(a-b))
assert abs(a-b) < 1.e-11
assert abs(a.imag)>1.e-7
