"""Independent two-cell spin check, m=2. Deterministic, no random inputs."""
from itertools import product
from math import exp
import numpy as np
import scipy
from scipy.linalg import expm


m, D, c, h, R = 2, exp(2), 0.114, 6.83, 0.53
u = 0.29+0.33j
angles = [0.47, -0.13]
E = np.eye(4**m)
up = np.array([[0.,0.],[1.,0.]])


def site(A, b, x):
    i = b*m+x
    return np.kron(np.eye(2**i), np.kron(A, np.eye(2**(2*m-1-i))))


z = [sum(site(np.diag([-1.,1.]),b,x) for x in range(m))/m for b in range(2)]
s = [sum(site(up,b,x) for x in range(m))/m for b in range(2)]
H = c*m*(D*(E-z[0]@z[1])+2*(s[0]@s[1].T+s[0].T@s[1])+h*(z[0]+z[1]))
Z = np.trace(expm(H))
charge = z[0]+z[1]
bias = np.diag(z[0]-z[1])/2
B = {0:E-np.diag(np.clip(4*abs(bias)-2,0,1))}
for k in range(1,2*m+1):
    B[k] = np.linalg.matrix_power((s[0]+s[1])/R,k)
    B[-k] = B[k].T
F = [expm(u*charge)@sum(np.exp(1j*k*t)*A for k,A in B.items())/Z for t in angles]


def run(kind, t):
    # Model a physical transfer or its same-direction reflected channel.
    channel = [(i,j,2*c*(D if i==j else 1.)) for i,j in product(range(2),repeat=2)]
    def unit(i,j):
        return np.outer(np.eye(2)[i],np.eye(2)[j])
    def edge(ch,x):
        i,j,_ = ch
        return site(unit(i,j),0,x),site(unit(i^kind,j^kind),1,x)
    A = sum(ch[2]*np.kron(*edge(ch,x))/m for ch in channel for x in range(m))
    dt = [expm(a*H) for a in t]
    U = expm((1-sum(t))*H)
    P = np.kron(U@F[0],U@F[1])
    for g in dt:
        P = P@np.kron(g,g)@A
    direct = np.trace(P)
    total = iid = 0j
    err = 0.
    for channels in product(channel,repeat=len(t)):
        raw = []
        for X in product(range(m),repeat=len(t)):
            value = []
            for b in range(2):
                charge_shift = (-1 if b and kind else 1)*sum(i-j for i,j,_ in channels)
                M = E.copy()
                for g,ch,x in zip(dt,channels,X,strict=True):
                    M = M@g@edge(ch,x)[b]
                M = M@U
                ans = np.trace(F[b]@M)
                band = np.exp(-1j*angles[b]*charge_shift)*np.trace(
                    expm(u*charge)@B.get(-charge_shift, E*0)@M)/Z
                err = max(err,abs(ans-band))
                value.append(ans)
            raw.append(value)
        amp = np.prod([ch[2] for ch in channels])
        total += amp*np.mean(np.prod(raw,axis=1))
        iid += amp*np.prod(np.mean(raw,axis=0))
    print("opposite" if kind else "same", "k", len(t), "direct", format(direct,".10g"),
          "shared err",format(abs(direct-total),".5g"),"mode err",format(err,".5g"),
          "independent bias",format(abs(iid-total),".5g"))
    assert abs(direct-total)<5e-12 and err<5e-12
    if len(t)>=2:
        assert abs(iid-total)>1e-6


if __name__ == "__main__":
    print("numpy",np.__version__,"scipy",scipy.__version__)
    print("m c h R tilt angles",m,c,h,R,u,angles)
    for kind in [1,0]:
        for gaps in [[],[0.31],[0.12,0.49],[0.25,0.001,0.749]]:
            run(kind,gaps)
