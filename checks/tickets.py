"""Test the two physical tickets on a small signed, complex spin trace."""
from itertools import product
import numpy as np
import scipy
from scipy.linalg import expm
from port import m, H, z, s, B, bias, charge, E, R

# Deterministic example including two different hopping directions.
u, w, twist = 0.33, 0.83, 0.41 - 0.15j
N = 2*(m+1)+1
signed = np.diag(bias/w)
F = expm(u*charge)
G = np.kron(s[0],s[1].T) + np.kron(s[1],s[0].T)
T = np.kron(H,E)+np.kron(E,H)+0.23*(np.exp(1j*twist)*G+np.exp(-1j*twist)*G.T)
rho = expm(T)
P = np.kron(F,F)@rho
lo = (s[0]+s[1]).T/R
ops = [E,signed,lo,lo.T]
print('numpy',np.__version__,'scipy',scipy.__version__)
print('m N u w twist',m,N,u,w,twist)
tickets, shape = [], []
for a,j in product([1,-1,1], range(2*N)):
    angle = j*np.pi/N
    M = (E+a*signed)/4
    M = M+sum(np.exp(1j*k*angle)*b/4 for k,b in B.items() if k!=0)
    tickets.append(F@M/(2*N))
    shape.append([1.,a,np.exp(1j*angle),np.exp(-1j*angle)])
X = np.stack(tickets)
Y = np.array(shape)
# Contraction with the two endpoint operators, no complex conjugation.
raw = np.einsum('aij,bkl,jlik->ab',X,X,rho.reshape([len(E)]*4),optimize=True)
target = np.array([[np.einsum('ij,ji',np.kron(A,C),P) for C in ops] for A in ops])
for bills in ([2,2,0],[2,2,2],[1,1,0]):
    W = np.repeat(bills,2*N)[:,None]*Y
    Z = W.T@raw@W
    err = np.max(np.abs(Z-target))/abs(target[0,0])
    print(bills,'relative max error',format(err,'.6g'))
    if bills==[2,2,0]:
        assert err < 1.e-11
    else:
        assert err > 0.25
