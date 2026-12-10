"""Finite-thickness static transmission, pinning Hessian and nominal pressure."""

from fractions import Fraction as F
from functools import cache
from math import comb, factorial
from pinning_winding import (Interval, SCALE, LENGTH, averaged_twist, box, device_coefficients,
                             display, geometry, modified)

B = F(999, 1000)
NOMINAL_P = 2 * 10**20 * 10**4 * F("1.602176634e-19")
MU_LO, MU_HI = F("1.256637060e-6"), F("1.256637063e-6")


def bounds(lo, hi):
    return Interval.from_rationals(lo, hi)


def infer_delta():
    def beta(t):
        return 10*t*(1/(B-t)**2-1/B**2)
    def bracket(target):
        lo, hi = F(0), F(1, 10)
        for _ in range(48):
            mid = (lo+hi)/2
            if beta(mid) < target:
                lo = mid
            else:
                hi = mid
        return lo, hi
    return bracket(2*MU_LO*NOMINAL_P/25)[0],bracket(2*MU_HI*NOMINAL_P/25)[1]


def tails(z, odd):
    term, total = box(1), box(0)
    assert z.lo >= 0 and z.hi <= SCALE
    for j in range(12):
        total += term
        term = term*z/box((2*j+1+odd)*(2*j+2+odd))
    return Interval(total.lo, total.hi+2*term.hi)


def shell(m,n,alo,ahi,count=64):
    aa,ab,ba,bb = box(1),box(0),box(0),box(1)
    t = bounds((B-ahi)/count,(B-alo)/count)
    for k in range(count):
        low = alo + (B-alo)*k/count
        high = ahi + (B-ahi)*(k+1)/count
        x = bounds(1/high,1/low)
        y = bounds(n*n*low+m*m/high,n*n*high+m*m/low)
        z = t.square()*x*y
        diag, series = tails(z,0), tails(z,1)
        off12, off21 = t*x*series, t*y*series
        aa,ab,ba,bb = (diag*aa+off12*ba,diag*ab+off12*bb,
                       off21*aa+diag*ba,off21*ab+diag*bb)
    return aa,ab,ba,bb


@cache
def robin(m,n,dl,dh):
    alo, ahi = B-dh, B-dl
    a, b, k2 = bounds(alo,ahi), box(B), bounds(10*dl,10*dh)
    ia0, da0 = modified(m,n,alo)
    ia1, da1 = modified(m,n,ahi)
    ia, da = Interval(ia0.lo,ia1.hi), Interval(da0.lo,da1.hi)
    ib, db = modified(m,n,B)
    aa,ab,cc,dd = shell(m,n,alo,ahi)
    x = a*box(n*n)*ia/da-k2/a.square()
    y = box(m*m)*k2/a.square()
    pa = x+(dd/cc)*y
    cross = box(m*m)*k2/(a*b*cc)
    eq = k2/b.square()*(box(1)+box(m*m)*(x*aa+y*ab)/(x*cc+y*dd))
    ne = eq/(b*box(n*n))
    assert pa.lo > 0 and ne.lo > 0, (m,n,"nonpositive impedance")
    return ne, cross/pa, ib, db, da


@cache
def response(m,n,dl,dh):
    ne,ratio,ib,db,da = robin(m,n,dl,dh)
    nb = ib/db
    # Robin is u=N_e u' on the outer face. A fictitious interior with
    # u=N_b u' plus a relative-displacement penalty P gives the same law.
    invp = (nb-ne)*box(B)*ib.square()/(ne*nb)
    _, sj, _ = geometry(m,n,B)
    q = box(1)+sj*invp
    multiplier = ratio*ib/(q*ne*da)
    return ib,invp,sj,q,multiplier


@cache
def exterior(m,n):
    # Use the same Peano comparison for the outer annulus, with variable
    # endpoint upper=1. The bottom row alone is needed here.
    t = box(1-B)
    x,y = bounds(F(1),1/B),bounds(n*n*B+m*m,n*n+m*m/B)
    z = t.square()*x*y
    return t*y*tails(z,1),tails(z,0)


def derivative(data,n):
    result = {}
    for m,(u,v) in data.items():
        d2 = box(n*n+F(m*m,B*B))*u - v/box(B)
        for sign in (-1,1):
            k = m+sign
            v0,w0 = result.get(k,(box(0),box(0)))
            mult = box(F(sign*m,B))
            result[k] = (v0+(v-mult*u)/box(2),
                         w0+(d2-mult*(v-u/box(B)))/box(2))
    return result


def mode_work(j,n,g,dl,dh,r,order):
    ne = robin(j,n,dl,dh)[0]
    c,d = exterior(j,n)
    rad = g/(c*ne+d*box(B))
    rows = [{j:(ne*rad,rad)}]
    taylor_states = [[rows[0]]]
    work, force_slope = box(0), box(0)
    for k in range(1,order+1):
        loads = {}
        for p in range(k):
            state = derivative(taylor_states[p][-1],n)
            taylor_states[p].append(state)
            for m,(u,v) in state.items():
                ne_m = robin(abs(m),n,dl,dh)[0]
                loads[m] = loads.get(m,box(0))+(u-ne_m*v)/box(factorial(k-p))
        one = {}
        for m,v in loads.items():
            cm,dm = exterior(abs(m),n)
            lm = cm/(dm*box(B))
            um = (box(0)-v)/(box(1)+lm*robin(abs(m),n,dl,dh)[0])
            one[m]=(um,box(0)-lm*um)
        rows.append(one)
        taylor_states.append([one])
        if k%2==0:
            coeff = g*one[j][0]/d
            work += box(r**k)*coeff
            power = box(1) if k==2 else bounds(0,r**(k-2))
            force_slope += box(F(k*(k-1),2))*power*coeff
    err = box(0)
    for p,data in enumerate(rows):
        start = order-p+1
        nn = n+j+p+2
        val = sum((u.magnitude_upper()+v.magnitude_upper()//nn+1
                   for u,v in data.values()),0)
        # The factorial-normalized derivative state has norm at most
        # 10^k * binom(nn+k-1,k) times the original weighted l1 state.
        # The tail ratio, after including the cubic angular weight, is < 1/2.
        radius = 2*r
        assert 10*radius*nn*8 < F(1,2)
        weight = 40*(nn+start+1)**3*(10*radius)**start*comb(nn+start-1,start)
        err += box(radius**p * weight)*Interval(0,val)
    # Dimensionless collar trace and extension constants from the memorandum.
    return work,force_slope,box(10000)*Interval(0,g.magnitude_upper())*err


def main():
    dl,dh = infer_delta()
    f,_ = device_coefficients()
    print("delta",display(bounds(dl,dh),12))
    h, core = box(0),{}
    for (j,n), c in f.items():
        ij,aj,sj,qj,t = response(j,n,dl,dh)
        core[j,n]=c*t
        curvature = box(0)
        for m in (j-1,j+1):
            im,am,sm,qm,_ = response(m,n,dl,dh)
            cj = box(1)/(box(n*B)*im*ij)
            curvature += (cj*aj*am+aj+am)*(box(1)+(cj-sm)*aj)/(qj.square()*qm)
        amplitude = c*box(F(2**j*factorial(j),n**j))
        h -= (amplitude*box(F(n,2))).square()*curvature
    print("centered Hessian",display(h,0))
    alo, ahi = B-dh,B-dl
    logratio = bounds((B-ahi)/B,(B-alo)/alo)
    force = box(2**37)*(box(B*B)-bounds(alo,ahi).square()+bounds(10*dl,10*dh)*logratio)
    print("scaled bend load",display(force,0),"linear displacement",display(force/h,14))
    for r in map(F,("1/2","3/4","4/5","33/40","17/20","7/8","9/10","19/20")):
        print("centered turns",r,display(box(LENGTH)*averaged_twist(core,r),6))
    shift, order = F(2,10**7), 6
    work, slope, err = box(0),box(0),box(0)
    for (j,n),c in f.items():
        g = c*box(F(2**j*factorial(j),n**j))*modified(j,n,F(1))[1]
        term,deriv,rem = mode_work(j,n,g,dl,dh,shift,order)
        work,slope,err = work+term,slope+deriv,err+rem
    margin = (work - Interval(-err.hi,err.hi))/box(2) - box(shift)*force
    print("nonlinear E(shift)-E(0)",display(work,3),"absolute error",display(err,6))
    print("boundary margin above center",display(margin,3))
    assert margin.lo > 0
    slope += Interval(-err.hi,err.hi)/box(shift**2)
    assert slope.lo > 0
    print("true radial/tangential force slope on disk",display(slope,0))
    print("nonlinear root displacement",display(force/slope,14))
    radius2 = bounds(alo,ahi).square()
    volume_ratio = (box(B*B)-radius2)/radius2
    ps_over_pc = (box(1)-bounds(10*dl,10*dh)/box(B*B))/bounds(
        2*MU_LO*NOMINAL_P/25,2*MU_HI*NOMINAL_P/25)
    support = box(F("5.9428"))*(box(1)+ps_over_pc*volume_ratio)
    both = support/(box(1)+ps_over_pc.square()*volume_ratio)
    print("gain-ten lower clocks in straight limit (s)",display(support,5),display(both,5))
    assert support.lo > box(F("15.2")).hi and both.lo > box(F(".49")).hi


if __name__=="__main__":
    main()
