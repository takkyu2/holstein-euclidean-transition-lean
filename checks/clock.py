#!/usr/bin/env python3
"""Test the spectral identity, complex-time inequality and physical group norm."""
import argparse
import numpy as np
from math import exp, sqrt


def bracket(a,b):
    return a@b-b@a


def sample(H,A,beta):
    en,u = np.linalg.eigh(H)
    e = en*beta
    B = u.T@A@u
    # A scalar shift cancels from all normalized expressions.
    e = e-e.min()
    weights = np.exp(-e)
    Z = weights.sum()
    drag = (weights[None,:]-weights[:,None])*(e[:,None]-e[None,:])
    form = np.sum(drag*B**2)/Z
    dbl = bracket(A.T,bracket(H,A))
    exact = beta*weights@np.diag(u.T@dbl@u)/Z
    assert abs(exact-form) < 1e-9
    return abs(exact-form), np.linalg.norm(dbl,2), e,B,form


def local(m,x,a):
    op = np.ones((1,1))
    for i in range(2*m):
        op = np.kron(op,a if i==x else np.eye(2))
    return op


def crystal(m,b,h):
    N = 4**m
    d,J = exp(2), exp(-2)*(1-exp(-2))/2
    z = [local(m,i,np.diag([-1,1])) for i in range(2*m)]
    u = [local(m,i,np.array([[0,0],[1,0]])) for i in range(2*m)]
    H = -m*h*J*sum(z)
    for i in range(m):
        for j in range(m,2*m):
            f = u[i]@u[j].T
            H += J*(d*(z[i]@z[j]-np.eye(N))-2*(f+f.T))
    return [sample(H,A,b/(m*J))[:2] for A in
            (sum(z[:m])/m, sum(u[m:])/m, sum(u[:m]).T/m)]


def stress(rng,n,trials):
    peaks = np.zeros(4)
    for _ in range(trials):
        H = np.diag(np.sort(rng.random(n)**2*20))
        B = rng.normal(size=(n,n))
        B = B/np.linalg.norm(B,2)
        gap,dbl,e,b,form = sample(H,B,1)
        z = 0.5 + 1j*rng.normal()*2
        K = np.diag(np.exp(-e*z))
        diff = bracket(K,b)
        norm = np.linalg.norm(diff,'fro')**2
        rhs = 8*(1+abs(z)**2)*form*np.exp(-e).sum()
        # In a weakly noncommuting regime compare the full time
        # placement error with the maximum permitted by the theorem.
        mix = 10**rng.uniform(-10,-3)
        C = (1-mix)*np.diag(np.sign(rng.normal(size=n)))+mix*b
        k = rng.integers(2,8)
        t = rng.exponential(size=k)
        t[rng.random(k)<0.25] = 0.
        if not t.sum():
            t[0] = 1.
        t = t/t.sum()
        factors = [C if j%2 else C.T for j in range(k)]
        timed,static = np.eye(n),np.eye(n)
        for M,u in zip(factors,t):
            timed = (timed*np.exp(-e*u))@M
            static = static@M
        delta = abs(timed.trace()-np.exp(-e)@np.diag(static))/np.exp(-e).sum()
        m = -np.log(4*form*mix**2)-1
        assert m>=0
        upper = 8*k*exp(-m/(2*(k+1)))
        assert norm <= rhs+1e-11 and delta <= upper+1e-12
        peaks = np.maximum(peaks,[gap,norm/rhs,delta,delta/upper])
    return peaks


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--seed',type=int,default=6087319)
    ap.add_argument('--trials',type=int,default=256)
    args = ap.parse_args()
    rng = np.random.default_rng(args.seed)
    print('seed',args.seed,'trials per n',args.trials)
    for m in [1,2,3,4]:
        results = np.array([v for c,h in [(1.,0.),(25.,7.3)] for v in crystal(m,c,h)])
        print('cell m=%d max identity residual %.6g double norm %.10g bound 32'
              % (m,*results.max(axis=0)))
        assert results[:,1].max()<=32
    print('stress n maxResidual maxHalfRatio maxTimedErr maxErrRatio')
    for n in [2,5,24,64]:
        print(n,*('%.7g' % x for x in stress(rng,n,args.trials)))


if __name__ == '__main__':
    main()
