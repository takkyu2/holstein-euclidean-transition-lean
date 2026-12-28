"""Independent angular-source test on one cell. All sites have two spin orbitals."""
import argparse
from itertools import product
from math import exp, factorial, sqrt
import numpy as np
from scipy import sparse
from scipy.linalg import expm
from scipy.special import eval_genlaguerre


def remove(a, n):
    col = np.arange(4**n)
    col = col[(col >> a) & 1 == 1]
    row = col ^ (1 << a)
    signs = [(-1)**int(x & ((1 << a)-1)).bit_count() for x in col]
    return sparse.csr_matrix((signs, (row, col)), (4**n, 4**n))


def d2(N):
    def item(i, j):
        k, l = sorted((i, j))
        return (exp(-2)*(-2 if i>j else 2)**(l-k)*sqrt(factorial(k)/factorial(l))
                * eval_genlaguerre(k, l-k, 4))
    return np.array([[item(i, j) for j in range(N)] for i in range(N)])


def place(A, n, u):
    return sparse.kron(sparse.eye(A.shape[0]**u),
        sparse.kron(A, sparse.eye(A.shape[0]**(n-u-1))),format="csr")


def physical(n, N):
    D = d2(N)
    return sum(sparse.kron(remove(2*i+1,n) @ remove(2*i,n),
        place(D,n,i),format="csr") for i in range(n))/n


def intersect(n, a, b):
    return np.array([x*b**n + np.ravel_multi_index(q,(b,)*n)
                     for x in range(4**n) for q in product(range(a), repeat=n)])


def spins(n, N):
    return np.array([sum(3*((x >> (n-i-1)) & 1) << (2*i) for i in range(n))*N**n
                     for x in range(2**n)])


def compare(n, a, b, rng):
    F, G = physical(n,a), physical(n,b)
    sl = intersect(n,a,b)
    low, high = spins(n,a), spins(n,b)
    sam = rng.choice(4**n * a**n,24,replace=False)
    Fa, Gb = sparse.eye(F.shape[0],format="csr")[:,sam], sparse.eye(G.shape[0],format="csr")[:,sl[sam]]
    vac = sparse.eye(G.shape[0],format="csr")[:,high]
    D = sum(place(np.array([[0.,1.],[0.,0.]]),n,i) for i in range(n)).toarray()/n
    err = 0.
    for j in range(1,n+2):
        Fa, Gb, vac = F@Fa, G@Gb, G@vac
        p = np.max(abs((Fa - Gb[sl]).data),initial=0.)
        r = np.max(abs(vac[high].toarray()-np.linalg.matrix_power(exp(-2)*D,j)))
        err = max(err,p,r)
        assert err < 1e-12
        if j>n:
            assert Fa.nnz == Gb.nnz == vac.nnz == 0
    assert len(low)==len(high)
    print("m, lower and upper K, max error",n//2,a-1,b-1,format(err,".6g"))


def check_word(m,num,rng):
    n, N = 2*m, 4**m
    d, R = exp(2),0.48
    E = np.eye(N)
    unit = [[np.outer(np.eye(2)[i],np.eye(2)[j]) for j in range(2)] for i in range(2)]
    group = {(b,i,j):sum(place(unit[i][j],n,x).toarray() for x in range(b*m,b*m+m))/m
        for b,i,j in product(range(2),repeat=3)}
    z = [group[b,1,1]-group[b,0,0] for b in [0,1]]
    l,r = group[0,0,1],group[1,0,1]
    H = m*(d*(z[0]@z[1])-2*(l@r.T + r@l.T) - 7.28*(z[0]+z[1]))
    H -= np.linalg.eigvalsh(H)[0]*E
    w = np.diag(z[0]-z[1])/2
    ramp = lambda u: np.clip(4*u-2,0,1)
    plus,minus = np.diag(ramp(w)),np.diag(ramp(-w))
    B = {0:E-plus-minus}
    for j in range(1,n+1):
        B[-j] = np.linalg.matrix_power((l+r)/R,j)
        B[j] = B[-j].T
    coeffs = []
    grid = np.arange(2*n+3)*(2j*np.pi/(2*n+3))
    for theta in grid:
        coeffs.append(plus+minus+sum(np.exp(theta*j)*M for j,M in B.items()))
    assert np.max(abs(np.mean(coeffs,axis=0)-E)) < 1e-11
    first = sum(np.exp(theta)*A for theta,A in zip(grid,coeffs))/len(grid)
    assert np.max(abs(first-(l+r)/R)) < 1e-11
    worst,peak = 0.,0.
    Z = np.trace(expm(-0.7*H))
    for _ in range(num):
        k = int(rng.integers(0,n+4))
        ts = 0.7*rng.dirichlet(np.ones(k+1))
        P,charge = E,0
        for dt in ts[1:]:
            b,i,j = map(int,rng.integers(0,2,3))
            P = (P @ expm(-dt*H)) @ group[b,i,j]
            charge += i-j
        P = P @ expm(-ts[0]*H)
        full = np.trace(sum(B.values())@P)/Z
        chosen = np.trace(B.get(-charge,0.*E)@P)/Z
        worst,peak = max(worst,abs(full-chosen)),max(peak,abs(full))
        assert abs(full-chosen)<1e-11 and abs(full)<=6.**k+1e-11
    print("m, tests, max charge-selection error, max trace",m,num,format(worst,".6g"),format(peak,".6g"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--seed",type=int,default=6031627)
    parser.add_argument("--words",type=int,default=128)
    args = parser.parse_args()
    rng = np.random.default_rng(args.seed)
    print("seed",args.seed)
    compare(2,4,8,rng)
    compare(4,2,4,rng)
    for m in (1,2,3):
        check_word(m,args.words,rng)
