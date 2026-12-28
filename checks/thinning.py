"""Exact finite checks of signed thinning and half-turn cancellation."""
from fractions import Fraction as F
from itertools import product

n = 7
p = F(1,11)
q = F(1,5000)
U = (1 << n)-1
N = range(n)
sub = [[t for t in range(1<<n) if (s&t)==t] for s in range(1<<n)]
bits = [[i for i in N if (s>>i)&1] for s in range(1<<n)]
links = [(i,(i+1)%n) for i in N]
halo = [sum(1<<j for j in N if any((i-j)%n in (0,1,n-1) for i in b)) for b in bits]
target = (1<<0) + (1<<4)
minority = 0b0010001
# Two isolated minority vertices. The unmarked stars do not connect the probes.
def cluster(B):
    D = 1
    while True:
        E = D
        for i in bits[B]:
            if halo[1<<i] & D:
                E |= halo[1<<i]
        if D==E:
            return D
        D = E
flags = [cluster(B|minority) for B in sub[U]]
coins = [p**len(b)*(1-p)**(n-len(b)) for b in bits]

# Nearest-neighbor factors along each selected set, and arbitrary signed
# local functions even under simultaneous reversal of the spins in their support.
def ticket(s):
    site = [(-1)**(((s>>((i-1)%n))^(s>>((i+1)%n)))&1) * (-1)**i for i in N]
    def w(C):
        d = len(bits[C])
        a = sum(((C>>i)&(C>>j))&1 for i,j in links)
        r = (-2)**a
        for i in bits[C]:
            r *= site[i]
        return r*q**d
    base = [w(C) for C in sub[U]]
    full = sum(base)
    amp = [v/p**len(bits[C]) for C,v in enumerate(base)]
    t = [coins[A]*sum(amp[C] for C in sub[A]) for A in sub[U]]
    assert min(t)>0 and sum(t)==full
    for C in sub[U]:
        assert sum(t[A] for A in sub[U] if (A&C)==C) <= full*(3*p)**len(bits[C])
    return t
rows = [ticket(s) for s in sub[U]]
discard, count = F(0),0
for s,A in product(sub[U],repeat=2):
    if (flags[A] & target)==target:
        continue
    assert rows[s][A]==rows[s^flags[A]][A]
    discard += rows[s][A]*(-1)**len(bits[s&target])
    count += 1
assert discard==0
print(f"cycle={n} p={p} scale={q} exact rational arithmetic, no random input")
print("spin configurations and active sets",len(rows)*len(rows[0]))
print("positive weights, exact reconstruction and all subset bounds passed")
print("disconnected cases",count,"sum of signed marginal",discard)
