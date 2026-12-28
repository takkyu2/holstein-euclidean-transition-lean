#!/usr/bin/env python3
"""Independent evaluation of the pole/latitude crossing. No diagonalization.
Keep the small displacements and the free energies relative to -Delta.
This is a deterministic arithmetic check, not an interval certificate.
"""
import argparse
from decimal import Decimal as D, localcontext


def small_log(q):
    """log(1+q) by the atanh series, including q much smaller than 1 ulp at 1."""
    x = q/(2+q)
    t, s = x, D(0)
    for n in range(200):
        old = s
        s += 2*t/(2*n+1)
        if old == s:
            return s
        t *= x*x
    raise ArithmeticError("log series")


def cross(c):
    d = D(2).exp()
    hc = (d*d-1).sqrt()
    b = d-hc
    z = hc/(d+1)

    def tail(field):
        return (-2*c*field).exp()

    def deficit(q):
        return 2*q/(1+q)

    dr = D(0)
    for _ in range(500):
        dr1 = deficit(tail(1-dr))
        if dr1 == dr:
            break
        dr = dr1
    else:
        raise ArithmeticError("radius")

    # At h=hc+dh, u=1-du and v=-1+dv, solve for the small quantities.
    def evaluate(dh):
        du, dv = D(0), D(0)
        for _ in range(500):
            qa = tail((hc+d)+dh-d*dv)
            qb = tail(b-dh-d*du)
            a, g = deficit(qa), deficit(qb)
            if (a, g) == (du, dv):
                break
            du, dv = a, g
        else:
            raise ArithmeticError("polar solution")
        fc = d*du*dv-(small_log(qa)+small_log(qb))/c
        fs = dr*dr-2*small_log(tail(1-dr))/c-dh*(2*hc+dh)/(d+1)
        zs = (hc+dh)/(d+1)
        dz = zs-(dv-du)/2
        w = 1-(du+dv)/2
        r2 = (1-dr)**2-zs**2
        return fs-fc, dz, r2, (1+d*(w*w-dz*dz)/r2)/2

    scale = tail(b)/(2*c*z)
    lo, hi = D(0), 2*scale
    assert evaluate(lo)[0] > 0 > evaluate(hi)[0]
    for _ in range(300):
        mid = (lo+hi)/2
        if evaluate(mid)[0] > 0:
            lo = mid
        else:
            hi = mid
    dh = (lo+hi)/2
    gap, dz, r2, pen = evaluate(dh)
    assert abs(gap) < scale*D("1e-85")
    assert 0 < dh < 4/c and D("0.8") <= dz <= D("0.9")
    assert 2*r2 > D("0.2") and pen >= 2
    print(f"c={c}  h*-hc={dh:.16E}  (Z7) ratio={dh/scale:.16f}  "
          f"zS-zC={dz:.16f}  K/c={2*r2:.16f}  P'/K={pen:.16f}")


def main():
    parse = argparse.ArgumentParser()
    parse.add_argument("--c", type=int, nargs="+", required=True)
    parse.add_argument("--precision", type=int, required=True)
    args = parse.parse_args()
    assert args.precision >= 110 and min(args.c) >= 32
    with localcontext() as ctx:
        ctx.prec = args.precision
        ctx.Emin, ctx.Emax = -(10**12), 10**12
        print(f"U=g=omega=1  decimal precision={ctx.prec}  bisections=300  no RNG")
        for c in args.c:
            cross(D(c))


if __name__ == "__main__":
    main()
