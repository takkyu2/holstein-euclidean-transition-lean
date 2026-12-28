"""A two-site second-order test in a spin-orbital basis. No random inputs."""
from math import exp, factorial
import numpy as np
import scipy
from scipy.special import eval_genlaguerre


def displacement(x,k):
    def val(n,j):
        a,b = sorted((n,j))
        return (exp(-x*x/2) * np.sqrt(factorial(a)/factorial(b))
                * (x if n>=j else -x)**(b-a) * eval_genlaguerre(a,b-a,x*x))
    return np.array([[val(n,j) for j in range(k+1)] for n in range(k+1)])


def fields(k):
    # Local order 00, 01, 10, 11, spin up first.
    ops = []
    for u in (0,1):
        A = np.zeros((4,4))
        for j in range(4):
            if (j>>u)&1:
                A[j^(1<<u),j] = (-1.)**(j % (1<<u)).bit_count()
        ops.append(np.kron(A,np.eye(k+1)))
    # Undisplaced odd oscillator rows, +1 in the empty sector, -1 in the pair sector.
    # Use 2*k+4 levels for the intermediate oscillator frame. The odd matrix is identity.
    upper = 2*k+4
    W = [displacement(x,upper)[:,:k+1] for x in (1,0,0,-1)]
    field = [np.block([[A[i*(k+1),j*(k+1)]*(W[i].T@W[j]) for j in range(4)]
                       for i in range(4)]) for A in ops]
    return np.array(field),np.diag(np.repeat([1.,-1.,-1.,1.],k+1))


def projected(k,bits):
    a,p = fields(k)
    # Group legs first, then include both directions. No sign supplied from the spin rules.
    A,B = [a.transpose(0,2,1)@p if bit else a for bit in bits]
    idx = [0,3*(k+1)]
    C = np.einsum('nxa,nyb->xyab',A[:,:,idx],B[:,:,idx])
    C += np.einsum('nax,nby->xyab',A[:,idx,:],B[:,idx,:])
    cost = np.tile(np.arange(k+1),4)+np.repeat([0,.5,.5,0],k+1)
    energy = cost[:,None]+cost[None,:]
    assert np.max(np.abs(C[energy==0]))==0
    T = C.reshape(-1,4)
    return T.T@np.divide(T,energy.reshape(-1,1),out=np.zeros_like(T),where=energy.reshape(-1,1)>0)


def exact(bits):
    J = exp(-2)*(1-exp(-2))/2
    idx = [1,2] if bits[0]!=bits[1] else [0,3]
    A = np.zeros((4,4))
    A[np.ix_(idx,idx)] = 2*J*np.array([[exp(2),1],[1,exp(2)]])
    return A


print("numpy",np.__version__,"scipy",scipy.__version__)
for kind,bits in [("transfer",(1,0)),("LL",(1,1)),("RR",(0,0))]:
    print(kind,"K, limiting matrix error, maximum exchange, maximum diagonal")
    for k in [0,1,2,4,8,12,16]:
        M = projected(k,bits)
        e = np.max(np.abs(M-exact(bits)))
        print(k,format(e,'.8g'),format(np.max(M-np.diag(M.diagonal())),'.13g'),
              format(M.diagonal().max(),'.13g'))
    assert e < 1.e-13
