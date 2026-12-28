"""Finite reflection and multiplicity tests. Deterministic, no seed."""
import numpy as np
import scipy
from scipy.linalg import eigh


def ops(n):
    # Tensor-factor index 0 is most significant.
    d = 1 << n
    p = np.diag([(-1.)**i.bit_count() for i in range(d)])
    f = np.zeros((n,d,d))
    for s in range(n):
        mask = 1 << (n-1-s)
        for i in range(d):
            if i & mask:
                f[s,i^mask,i] = (-1.)**(i // (2*mask)).bit_count()
    return p, f


def together(a,b):
    h,f,arms = a
    g,k,legs = b
    t = np.kron(h.conj(),np.eye(len(g)))+np.kron(np.eye(len(h)),g)
    t += sum(np.kron(x.conj(),y) for x,y in zip(arms,legs,strict=True))
    assert np.linalg.norm(t-t.T.conj()) < 1e-12
    return t, np.kron(f.conj(),k)


def eval_trace(a,b):
    t,k = together(a,b)
    e,v = eigh(t)
    return np.exp(e) @ np.sum(v.conj()*(k@v),axis=0)


def hops(f,pairs):
    m = sum(f[i].T @ f[j] for i,j in pairs)
    return m+m.T


def channels(left, fs, p, repeats=1):
    h = [x.T @ p if left else x for x in fs]
    return [y for x in h for y in (x,x.T)]*repeats


def arm(left,n,pairs,weights,read,ports):
    p,f = ops(n)
    h = sum(w * x.T @ x for w,x in zip(weights,f,strict=True))
    if pairs:
        h += 0.81*hops(f,pairs)
    z = np.diag(np.exp(sum(w*np.diag(x.T@x) for w,x in zip(read,f,strict=True))))
    return h, z, channels(left,f[ports],p)


def small_split():
    # Spinless CAR test. Two disjoint centers with a single internal link
    # per arm. In the joined variant the two center labels are identified.
    a = arm(True,2,[],[.11,-.17],[.13j,.22j],[0,1])
    b = arm(False,3,[(0,2),(1,2)],[.2,-.1,.6],[.18j,.51j,-.24j],[0,1])
    c = arm(False,4,[(0,2),(1,3)],[.2,-.1,.6,.6],[.18j,.51j,-.24j,-.24j],[0,1])
    z = 1+np.exp(.6-.24j)
    c = c[0],c[1]/z,c[2]
    r = [a,b,c]
    gram = np.array([[eval_trace(x,y) for y in r] for x in r])
    mn = np.linalg.eigvalsh(gram).min()
    ratio = abs(gram[0,1]-gram[0,2])**2 / (
        gram[0,0]*(gram[1,1]+gram[2,2]-gram[1,2]-gram[2,1])).real
    assert np.max(abs(gram-gram.T.conj())) < 2.e-9 and mn > -1.e-9 and 0 < ratio <= 1
    print("spinless cut, minimum Gram eigenvalue, difference ratio",f"{mn:.11g}",f"{ratio:.11g}")
    for left in (False,True):
        x = arm(left,2,[],[.11,-.17],[.13j,.22j],[0,1])
        y = [arm(left,1,[],[u],[v],[0]) for u,v in zip([.11,-.17],[.13j,.22j])]
        err = abs(eval_trace(x,x)-eval_trace(y[0],y[0])*eval_trace(y[1],y[1]))
        print("independent doubled blocks, left",left,"error",f"{err:.11g}")
        assert err < 1.e-11


def cell(t,left,r):
    # Spinful m=1, oscillator compression K=0, both group orientations.
    # The exponent includes the chemical potential in the original block.
    p,f = ops(4)
    n = np.array([x.T@x for x in f])
    eye = np.eye(16)
    q = sum(n)-2*eye
    e = sum(.5*(n[i]+n[i+1]-2*n[i]@n[i+1]) for i in (0,2))
    t0 = np.exp(-1.)*hops(f,[(0,2),(1,3)])
    pair = f[1]@f[0]+f[3]@f[2]
    eta = .18*np.exp(.51j)
    probe = eye+eta*pair+eta.conjugate()*pair.T
    leg = f if left else f[[2,3,0,1]]
    return -e+t*t0+t*t*.33*q, probe, channels(left,np.sqrt(t/np.e)*leg,p,r)


def projected(a,b,t):
    u,k = together(a,b)
    base = together(cell(0,True,1),cell(0,False,1))[0]
    ids = np.flatnonzero(np.diag(base)==0)
    ext = np.flatnonzero(np.diag(base)<0)
    low = np.ix_(ids,ids)
    jump = u[np.ix_(ext,ids)]/t
    eff = u[low]/t**2 + (jump.T/(-np.diag(base)[ext])) @ jump
    def value(m,w):
        e,v = eigh(m)
        return (np.exp(.41*e) @ np.sum(v*(w@v),axis=0)).real
    x,y = value(u/t**2,k),value(eff,k[low])
    return eff,x/y


print("NumPy",np.__version__,"SciPy",scipy.__version__,"deterministic, no seed")
small_split()
for kind,ends in [("physical",(True,False)),("LL",(True,True)),("RR",(False,False))]:
    print("spinful K=0",kind,"t, relative errors for two amplitudes, multiplicity residual")
    for t in (0.1,0.02,0.004):
        runs = [projected(*(cell(t,l,r) for l in ends),t) for r in (0,1,2)]
        m0,m1,m2 = (a for a,_ in runs)
        err = np.max(abs((m2-m0)-4*(m1-m0)))
        diff = [abs(runs[j][1]-1) for j in (1,2)]
        print(t,*(f"{d:.11g}" for d in diff+[err]))
        assert np.linalg.norm(m1-m0) > .5 and err < 1.e-11
    assert max(diff) < 1.e-4
