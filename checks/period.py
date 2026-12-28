"""Finite angular identity at m=1, K=0, d=1, L=3. Deterministic."""
from itertools import product
from math import exp, pi
import numpy as np
import scipy

L, N, t, beta, h = 3, 3, .49, 2.1, 6.71
J, delta = exp(-2)*(1-exp(-2))/2, exp(2)
c, mu = beta*J*t*t, J*t*t*h
x, y, a, b = .96, -.92, .8, .56
jump = 2*a-x-y
E_c, E_s = 2*c*delta*(1-x*y), 2*c*(delta*(1-a*a)+b*b)
r = exp(E_c-E_s)
rho = np.array([1.,1.,r])/(2+r)
z = np.array([x+y,x+y,2*a])
# Isolated two-spin cell with fields h and the exact exchange matrix.
spin = np.diag(c*h*np.array([-2.,0.,0.,2.]))
spin[1:3,1:3] += 2*c*np.array([[delta,1.],[1.,delta]])
Zs = np.exp(np.linalg.eigvalsh(spin)).sum()


def sectors():
    """Ordinary spin-orbitals, two single-particle hops on every Z8 edge."""
    nsites = 2*L
    links = [(2*v,2*((v+i)%L)+1) for v in range(L) for i in (0,1,-1)]
    assert len(set(links)) == 3*L
    blocks = {}
    for u in range(1 << (2*nsites)):
        key = tuple(sum((u >> (2*i+p)) & 1 for i in range(nsites)) for p in (0,1))
        blocks.setdefault(key,[]).append(u)
    for key,states in blocks.items():
        ranks = {s:i for i,s in enumerate(states)}
        charge = sum(key)-nsites
        H = np.zeros((len(states),len(states)))
        for col,s in enumerate(states):
            H[col,col] = .5*sum(((s >> (2*j)) & 3) in (1,2) for j in range(nsites)) - mu*charge
            for i,j in links:
                for k in (0,1):
                    l,m = sorted([2*i+k,2*j+k])
                    if ((s>>l)^(s>>m)) & 1:
                        tail = (s >> (l+1)) & ((1 << (m-l-1))-1)
                        other = s ^ (1<<l) ^ (1<<m)
                        H[ranks[other],col] -= t*exp(-1)*(-1)**tail.bit_count()
        assert np.array_equal(H,H.T)
        yield charge,states,H


def kernels():
    # Keep only pairs of basis states connected by a product of pair powers.
    pairs = np.array([(p,q) for p,q in product(range(16),repeat=2)
                      if all(l==m or {l,m}=={0,3} for l,m in
                             [(p%4,q%4),(p//4,q//4)])])
    assert len(pairs)==36
    I,J = pairs.T
    ix = (I[:,None,None]+16*I[None,:,None]+256*I[None,None,:])
    jx = (J[:,None,None]+16*J[None,:,None]+256*J[None,None,:])
    K = np.zeros_like(ix,dtype=float)
    spectrum = []
    for q,states,H in sectors():
        lam,V = np.linalg.eigh(H)
        spectrum.append((q,lam))
        M = (V*np.exp(-beta*lam))@V.T
        ranks = np.full(4096,-1,dtype=int)
        ranks[states] = np.arange(len(states))
        keep = (ranks[ix]>=0)&(ranks[jx]>=0)
        K[keep] = M[ranks[jx[keep]],ranks[ix[keep]]]
    return I,J,K,spectrum


def single(I,J,u,*,axial=False):
    # Low two bits describe the A group. Raising the Fourier index creates a pair.
    p = np.zeros((4,4))
    p[0,3] = exp(-2)
    X = (np.kron(np.eye(4),p)+np.kron(p,np.eye(4)))/(exp(-2)*b)
    number = np.array([-1.,0.,0.,1.])
    Q, C = number[np.arange(16)%4], number[np.arange(16)//4]
    A = np.clip(2*(Q-C)-2,0,1)
    B = np.clip(2*(C-Q)-2,0,1)
    if axial:
        f = np.clip((Q-C)/(x-y), -2., 2.)
        S = abs(1-abs(f))
        A, B = (1-S+f)/2, (1-S-f)/2
    entries,weights,alts = [],[],[]
    for color,mask in enumerate((A,B,1-A-B)):
        for k in range(2*N):
            F = np.diag(mask.astype(complex))
            if color==2:
                for n in (1,2):
                    T = np.linalg.matrix_power(X,n)*np.exp(-1j*n*pi*k/N)
                    F += T+T.conj().T
            F = np.exp(u*(Q+C-z[color]))[:,None]*F/(Zs*rho[color])
            entries.append(F[I,J])
            weights.append(Zs*rho[color]*exp(u*z[color])/(2*N))
            alts.append(Zs/((2+r)*2*N)*exp(E_c+(x+y)*u+
                        u*jump*(color==2)-(E_s if color==2 else E_c)))
    assert np.allclose(weights,alts,atol=5e-15,rtol=1e-14)
    return np.array(entries),np.array(weights)


if __name__=='__main__':
    print('numpy',np.__version__,'scipy',scipy.__version__)
    print('L N t beta h c mu',L,N,t,beta,h,c,mu)
    print('x y a b r jump',x,y,a,b,r,jump)
    I,J,K,spectrum = kernels()
    for ell in [-.62,0.,.42]:
        u = ell/jump
        direct = sum(np.exp(-beta*(lam-u*q/beta)).sum() for q,lam in spectrum)
        F,w = single(I,J,u)
        T = np.einsum('ijk,ai,bj,ck->abc',K,F,F,F,optimize=True)
        total = np.einsum('abc,a,b,c',T,w,w,w)
        rot = [i//(2*N)*(2*N)+(i+N)%(2*N) for i in range(len(w))]
        swap = list(range(2*N,4*N))+list(range(2*N))+list(range(4*N,6*N))
        error = lambda p: np.max(abs(T-T[np.ix_(p,p,p)]))/np.max(abs(T))
        err = [abs(total/direct-1),np.max(abs(T.imag))/np.max(abs(T)),error(rot),error(swap)]
        print('ell, direct Z, angular Z, min/max weight',ell,format(direct,'.13g'),
              format(total.real,'.13g'),format(T.real.min(),'.7g'),format(T.real.max(),'.7g'))
        print('relative errors: Z, imaginary, rotation, group exchange',
              ' '.join(format(e,'.6g') for e in err))
        assert max(err)<1.e-11
