#!/usr/bin/env python3
"""Dense bit words versus independent tridiagonal spin addition. Deterministic."""
from math import comb, exp, log, sqrt
import argparse
import numpy as np
from scipy.linalg import eigh_tridiagonal
from scipy.special import logsumexp, xlogy

D = exp(2)
HC = sqrt(D*D-1)


def dense(m):
    """Physical 2m-site spin operator, J factored out. Build by spin flips."""
    blocks = []
    for n in range(2*m+1):
        states = [i for i in range(1 << (2*m)) if i.bit_count() == n]
        where = {i: j for j, i in enumerate(states)}
        a = np.zeros((len(states),len(states)))
        minus = []
        for j, i in enumerate(states):
            left = (i & ((1<<m)-1)).bit_count()
            minus.append((2*left-n)/m)
            for x in range(m):
                for y in range(m,2*m):
                    if (i >> x ^ i >> y) & 1:
                        a[j,j] -= 2*D
                        a[j,where[i ^ (1 << x) ^ (1 << y)]] -= 2
        ev, u = np.linalg.eigh(a)
        proj = np.clip(4*np.abs(minus)-2,0,1) @ (u*u)
        blocks.append((ev,np.full(len(ev),2*(n-m)),proj))
    return [np.concatenate(col) for col in zip(*blocks)]


def entropy(r):
    x = (1+r)/2
    return -xlogy(x,x) - xlogy(1-x,1-x)


def groups(m):
    for k in range(m//2+1):
        p = m-2*k
        multi = comb(m,k) - (comb(m,k-1) if k else 0)
        yield p, multi


def reduced(m):
    count = sum((p+1)*mu for p,mu in groups(m))
    rank = sum((p+1)*mu*exp(-m*entropy(p/m)) for p,mu in groups(m))
    assert count == 2**m and rank <= (m+1)**2
    blocks = []
    total = 0
    for p,mu in groups(m):
        for q,nu in groups(m):
            ent = entropy(p/m)+entropy(q/m)
            for z in range(-p-q,p+q+1,2):
                a = np.arange(max(-p,z-q),min(p,z+q)+1,2,dtype=float)
                b = z-a
                diag = D*(a*b-m*m)
                off = -0.5*np.sqrt((p-a)*(p+a+2)*(q+b)*(q-b+2))[:-1]
                en, u = (eigh_tridiagonal(diag,off,lapack_driver='stev')
                         if len(a)>1 else (diag,np.ones((1,1))))
                prob = u*u
                proj = np.clip(2*np.abs(a-b)/m-2,0,1) @ prob
                rp = np.sqrt((p*p-a*a)*(q*q-b*b))
                classical = ((D*a*b-rp)/(m*m)) @ prob
                slack = en/(m*m) + D + 4/sqrt(m) + 4/m - classical
                assert slack.min() >= -1e-10
                total += len(en)*mu*nu
                blocks.append((en, np.full(len(en),z), proj,
                    np.full(len(en),log(mu*nu)), classical, np.full(len(en),ent), slack))
    assert total == 4**m
    return [np.concatenate(col) for col in zip(*blocks)], rank


def stats(m, c, h, data):
    en,z,proj = data[:3]
    w = -c*(en/m-h*z)
    if len(data) > 3:
        w = w + data[3]
    lz = logsumexp(w)
    pr = np.exp(w-w.max())
    pr /= pr.sum()
    common = [lz/(m*c), pr@z/(2*m), pr@proj]
    if len(data) == 3:
        return np.array(common)
    cost,ent,slack = data[4:]
    gap = pr@(cost-h*z/m-ent/c)
    err = pr@slack
    # Compare with valid unit-radius trials. Exact global minimization
    # is not needed for the combined upper bound.
    lo = min(-D,-1-h*h/(D+1))
    assert common[0] >= D-lo-1e-10
    assert common[0] + gap + err - D <= 4/sqrt(m)+4/m+4*log(m+1)/(m*c)+1e-10
    return np.array(common+[gap-lo,err])


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--m',nargs='+',type=int,default=[1,2,3,4,5,8,16,32,48])
    args = parser.parse_args()
    print('deterministic U=g=omega=1; D=%.15g hc=%.15g; J factored out' % (D,HC))
    print('m rank_sum c h-hc logZ/(mc) axial/(2m) wC E[F]-trial E[slack]')
    for m in args.m:
        blocks,rank = reduced(m)
        if m <= 5:
            physical = dense(m)
            delta = max(np.max(np.abs(stats(m,c,h,blocks)[:3]-stats(m,c,h,physical)))
                for c in [0.3,2,32,512] for h in [0,HC-0.04,HC,HC+0.03])
            print('m=%2d dense/reduced max error %.3g' % (m,delta))
            assert delta < 1e-9
        for c in [64,1000000]:
            for offset in [-0.04,0.,0.03]:
                res = stats(m,c,HC+offset,blocks)
                print('%2d %.5f %7d %+.2f' % (m,rank,c,offset),
                      ' '.join('%.10g' % x for x in res))


if __name__ == '__main__':
    main()
