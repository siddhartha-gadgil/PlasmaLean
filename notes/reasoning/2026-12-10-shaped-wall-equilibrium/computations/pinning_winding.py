"""Centered thin-middle limit of N-220. All check arithmetic is outward dyadic."""

from fractions import Fraction as F
from functools import lru_cache
from math import factorial
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] /
                       "2026-12-09-shaped-wall" / "computations"))
from finite_packet import (Interval, SCALE, LENGTH, averaged_twist,
                           device_coefficients, radial_values)


def box(q):
    q = F(q)
    return Interval.from_rationals(q, q)


@lru_cache(None)
def modified(m, n, r):
    normalization = box(F(2**m * factorial(m), n**m))
    value, radial_derivative = radial_values(m, n, r)
    return value / normalization, radial_derivative / normalization


@lru_cache(None)
def geometry(m, n, b):
    ib = modified(m, n, b)[0]
    ir, dr = modified(m, n, F(1))
    # 1/(r I_m(nr)^2) decreases. One panel encloses this short radial integral.
    width = box(1-b)
    left = width / ir.square()
    right = width / (box(b) * ib.square())
    s0 = box(1) / (ir * dr) + Interval(left.lo, right.hi)
    stiffness = box(F(m*m)/(b**3*n*n*(m*m+n*n*b*b))) / ib.square()
    return ib, s0, stiffness


def centered(f, lam, b):
    transmissions = {}
    hessian = box(0)
    for (j, n), c in f.items():
        ij, sj, pj = geometry(j, n, b)
        dj = box(lam) * pj
        wj = box(1) / (sj + dj)
        transmissions[j, n] = c * dj * wj
        curvature = box(0)
        for m in (j-1, j+1):
            im, sm, pm = geometry(m, n, b)
            dm = box(lam) * pm
            cross = box(1) / (box(n*b) * im * ij) + dj + dm
            curvature += cross * (cross / (sm + dm) - box(1))
        amplitude = c * box(F(2**j * factorial(j), n**j))
        hessian -= (amplitude * wj * box(F(n,2))).square() * curvature
    return hessian, transmissions


def display(x, places=6):
    power = 10**places
    return (x.lo*power // SCALE, -((-x.hi*power)//SCALE))


def witness(f):
    b = F(999,1000)
    h, core = centered(f, F(10), b)
    assert h.lo > 5*10**18*SCALE and h.hi < 53*10**17*SCALE
    print("Lambda 10 translation coefficient", display(h, 0))
    radii = (F(3,4), F(25,32), F(13,16), F(53,64), F(27,32))
    turns = [box(LENGTH) * averaged_twist(core, r) for r in radii]
    for r, v in zip(radii, turns):
        print("radius", r, "turns (endpoints / 10^6)", display(v))
    for i, denominator in ((1,8),(3,2)):
        square = box(F(2,denominator**2))
        assert turns[i].lo > 0 and turns[i].square().hi < square.lo
        assert square.hi < turns[i+1].square().lo
        shear = (turns[i]-turns[i-1]) / box((radii[i]**2-radii[i-1]**2)/2)
        assert shear.lo > (box(F(27,10) if i==1 else F(15))).hi
        print("backward secant (endpoints / 10^6)", display(shear))
    # Independent normalization check. In the zero-coupling, zero-gap limit,
    # the Dirichlet shape derivative gives sum of squared wall data divided by 2.
    h0, _ = centered(f, F(0), F(1))
    base = sum(((c * radial_values(j,n,F(1))[1]).square()
                for (j,n),c in f.items()), box(0)) * box(F(1,2))
    ratio = h0/base
    assert box(F(999999999,10**9)).hi < ratio.lo <= SCALE <= ratio.hi
    assert ratio.hi < box(F(1000000001,10**9)).lo


if __name__ == "__main__":
    f, _ = device_coefficients()
    if len(sys.argv)==1:
        witness(f)
    else:
        lam = F(sys.argv[1])
        radii = tuple(map(F, sys.argv[2:])) or (F(1,2), F(3,4), F(7,8), F(99,100))
        h, core = centered(f, lam, F(999,1000))
        print("Lambda", lam, "H (integer endpoints)", display(h, 0))
        for r in radii:
            print("radius", r, "turns (endpoints / 10^6)",
                  display(box(LENGTH) * averaged_twist(core, r)))
