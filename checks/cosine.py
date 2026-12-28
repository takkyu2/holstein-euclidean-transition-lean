"""Independent scalar quadratures. No sampling noise, all inputs below."""
import numpy as np
import math

alpha, a = 1.001, 1.0e-6
print("numpy", np.__version__, "alpha", alpha, "radius", a)
# Solve the monotone pullback by bracketing, without evaluating its derivative.
def inv(y):
    l, r = y - 1, y + 1
    for _ in range(60):
        z = (l + r) / 2
        take = z - np.sin(z) / alpha < y
        l, r = np.where(take, z, l), np.where(take, r, z)
    return (l + r) / 2

def G(y):
    t = inv(y)
    return 2 * np.sin(t / 2)**2 * (1 - np.cos(t / 2)**2 / alpha)

def rule(l, r, n):
    y, w = np.polynomial.legendre.leggauss(n)
    return (l + r + y * (r-l))/2, (r-l)*w/2

v, w = rule(-a, a, 64)
cost = G(v)
for tau in (1, 10, 1000, 100000):
    # Direct evaluation of the curvature from the tilted variance.
    ratios = []
    for x in (0, 1e-6, .003, .03, .1, .2, 1., math.pi):
        k = alpha*tau**2
        logw = -tau**2 * cost + k*(x*v-v*v/2)
        prob = w*np.exp(logw-logw.max())
        prob /= prob.sum()
        variance = prob @ (v - prob @ v)**2
        ratios.append(1-k*variance)
    print(f"tau={tau} curvature/k in [{min(ratios):.12g},{max(ratios):.12g}]")
    assert min(ratios) >= 63/64 and max(ratios) <= 1
# Compare the periodic lift on four sheets on each side, integrated in v,
# against the Jacobian integral evaluated in the original tangent coordinate.
for tau in (1, 2, 4, 8):
    y0, w0 = rule(-math.pi, math.pi, 32)
    vs, ws = [], []
    for side in (-1,1):
        points = [0, a,*np.geomspace(2*a, math.pi, 32)]
        for i,j in zip(points,points[1:]):
            t, q = rule(i,j,24)
            vs.extend(side*t)
            ws.extend(q)
    z = np.array(vs)
    A = np.array(ws) * np.exp(-tau**2*G(z))
    z = (z[None,:]+2*math.pi*np.arange(-4,5)[:,None]).ravel()
    weights = np.tile(A,9)
    grid = ((np.arange(-128,128)[:,None]+.5)*math.pi/8+y0[None,:]/16).ravel()
    wg = np.tile(w0/16,256)
    errors = []
    for x in np.linspace(-math.pi,math.pi,33):
        res = weights @ np.exp(-alpha/2 * (tau*(z-x))**2)
        gap = np.cos(x)-np.cos(x+grid)-grid*np.sin(x+grid)+alpha*grid**2/2
        norm = wg @ (np.exp(-tau**2*gap)*(1-np.cos(x+grid)/alpha))
        errors.append(abs(math.log(res / norm) + tau**2*(1-math.cos(x))))
    print(f"tau={tau} max |log lift + K W|={max(errors):.4g}")
    assert max(errors) < 1e-9
