"""An electron winding phase on a loop is invariant under integer gradients."""
from math import pi, cos, remainder
from random import Random

rng = Random(4096)
turn = 2*pi


def wrap(x):
    y = remainder(x, turn)
    a = abs(y)
    z = a if a <= pi/4 else pi-a if a >= 3*pi/4 else a-(2/pi)*(a-pi/4)**2
    return z if y >= 0 else -z


def project(q):
    return q[:-1] + [-sum(q[:-1]) + wrap(sum(q))]


def f(q):
    return cos(sum(q)/2) * cos(q[0])


n = 8
N = 2000
err = 0.
for _ in range(N):
    x = [rng.uniform(-pi, pi) for _ in range(n)]
    q = [x[i]-x[i-1]+rng.uniform(-1,1)/(6*(n+1)) for i in range(n)]
    err = max(err, max(abs(a-b) for a,b in zip(q, project(q))))
    y = [rng.uniform(-3*pi, 3*pi) for _ in range(n)]
    z = [a+turn*rng.randrange(-4,5) for a in y]
    err = max(err, abs(f(project(z))-f(project(y))))
    assert abs(f(project([-a for a in y]))-f(project(y))) < 1e-12
for a in range(-24, 25):
    for r in range(3, 13):
        h = 2.**(-r)
        t = a*pi/4
        for u in [t, t+h/2, t-h/2]:
            assert abs(wrap(u+h)+wrap(u-h)-2*wrap(u)) <= 2*h*h
assert err < 1e-12
print("loop length", n, "samples", N, "seed 4096")
print("max absolute deviation for physical phase or period", format(err, ".6g"))
print("inversion and second differences at all joins passed")
