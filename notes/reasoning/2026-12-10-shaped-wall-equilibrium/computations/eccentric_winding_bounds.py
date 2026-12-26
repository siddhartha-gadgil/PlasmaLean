"""A posteriori bounds for the finite-thickness eccentric first-order core packet."""

from functools import lru_cache
from fractions import Fraction as F
from math import comb, factorial
import sys
from finite_neutral_winding import (pressure_parameters, mode_transfer, packet, radial,
                                    box, shown, I, SCALE)
from pinning_winding import modified
from finite_pressure_winding import series


def up(x):
    return I(0,x.magnitude_upper())


@lru_cache(None)
def shell(m,n,left,right):
    """Positive matrix product in the (u,r u') state."""
    aa,ab,ca,cb=box(1),box(0),box(0),box(1)
    panels=8
    h=(right-left)/box(panels)
    for t in range(panels):
        rl=left+h*box(t)
        rr=left+h*box(t+1)
        ix=I((box(1)/rr).lo,(box(1)/rl).hi)
        iy=I((box(n*n)*rl+box(m*m)/rr).lo,(box(n*n)*rr+box(m*m)/rl).hi)
        z=h.square()*ix*iy
        diag,odd=series(z,0),series(z,1)
        p,q=h*ix*odd,h*iy*odd
        aa,ab,ca,cb=diag*aa+p*ca,diag*ab+p*cb,q*aa+diag*ca,q*ab+diag*cb
    return aa,ab,ca,cb


AL,AH,BR,K2=pressure_parameters()
A,B=box(AL,AH),box(BR)
GAIN_HORIZON=box(packet.LENGTH)
LIMIT=F(sys.argv[1]) if len(sys.argv)>1 else F(1,5000000)


@lru_cache(None)
def radial_response(m,n):
    """Wall potential and core-edge potential per unit outer normal derivative."""
    m=abs(m)
    if m:
        u0,d0=radial(m,n,AL)
        u1,d1=radial(m,n,AH)
        nc=I(u0.lo,u1.hi)/I(d0.lo,d1.hi)
        am,_,cm,dm=shell(m,n,A,B)
        l11=A*box(n*n)*nc+K2/A.square()*(box(m*m)*dm/cm-box(1))
        l22=K2/B.square()*(box(m*m)*am/cm+box(1))
        cross=box(m*m)*K2/(A*B*cm)
        assert l11.lo>0
        ne=(l22-cross.square()/l11)/(B*box(n*n))
        core=nc*cross/l11
    else:
        ne=K2/(B*B.square()*box(n*n))
        core=box(0)
    assert ne.lo>0
    ao,bo,co,do=shell(m,n,B,box(1))
    den=co*ne+do*B
    return (ao*ne+bo*B)/den,core/den


def shift_derivative(n,terms,r=F(1)):
    """Apply partial_x to a screened harmonic and its radial derivative at radius r."""
    result={}
    for m,(u,v) in terms.items():
        for sgn in (-1,1):
            target=m+sgn
            z=(v-box(sgn*m/r)*u)*box(F(1,2))
            dz=((box(n*n+m*(m+sgn)/(r*r))*u-box((1+sgn*m)/r)*v)*box(F(1,2)))
            p,q=result.get(target,(box(0),box(0)))
            result[target]=p+z,q+dz
    return result


def approximate(n,j,order):
    """Taylor coefficients for boundary correction to order 'order', unit primary load."""
    loads=[{j:box(1)}]
    for ell in range(1,order+1):
        result={}
        for q in range(1,ell+1):
            term={m:(radial_response(m,n)[0]*g,g) for m,g in loads[ell-q].items()}
            for _ in range(q):
                term=shift_derivative(n,term)
            for m,(_,v) in term.items():
                result[m]=result.get(m,box(0))+v*box(F((-1)**(q+1),factorial(q)))
        loads.append(result)
    return loads


@lru_cache(None)
def derivative_bounds(m,n,r,k):
    """Componentwise derivative of a regular wave per unit edge potential."""
    denominator=modified(abs(m),n,AL)[0]
    return sum((modified(abs(m+2*p-k),n,r)[0]*box(comb(k,p))
                for p in range(k+1)),box(0))*box(F(n**k,2**k))/denominator


def first_stage():
    f,_=packet.device_coefficients()
    order=4
    total={r:[box(0),box(0)] for r in (AH,F(53,64))}
    edge=box(0)
    radius=F(53,64)
    assert 0<LIMIT<=F(1,5000000)
    assert K2.hi < box(AL**4/(2*BR**2)).lo and K2.lo>box(F(3,8)).hi
    assert BR > F(26,25)*AH
    # Positive geometric power moments through cubic order.
    q=F(25,26)
    exact=(q/(1-q),q/(1-q)**2,q*(1+q)/(1-q)**3,q*(1+4*q+q*q)/(1-q)**4)
    moment=[sum(F(800*comb(k,p)*34**(k-p)*3**p)*exact[p]
                for p in range(k+1)) for k in range(4)]
    assert all(x>0 for x in moment)
    for (j,n),c in f.items():
        loads=approximate(n,j,order)
        g=up(c*radial(j,n,F(1))[1])
        leading=g*up(radial_response(j,n)[1])
        pert={}
        for ell in range(1,order+1):
            for m,amp in loads[ell].items():
                if m:
                    pert[m]=pert.get(m,box(0))+g*box(LIMIT**ell)*up(amp*radial_response(m,n)[1])
        residual=box(0)
        for ell,amps in enumerate(loads):
            k=order+1-ell
            norm=sum((up(amp)*I(0,max(radial_response(m,n)[0].magnitude_upper(),box(F(1,30)).hi))
                      for m,amp in amps.items()),box(0))
            residual+=box(F(2*60**(k+1),factorial(k))*LIMIT**(order+1))*norm*g
        # Fourier decay of exact first-order core correction from a residual wall load.
        err=[box(64*o)*residual for o in moment]
        amplitudes=pert.copy()
        amplitudes[j]=amplitudes.get(j,box(0))+leading
        for m,zm in amplitudes.items():
            for l,zl in amplitudes.items():
                if m>=l:
                    continue
                tm=box(n+2*abs(m)/AL)
                tl=box(n+2*abs(l)/AL)
                edge+=GAIN_HORIZON*zm*zl*box(F(l-m,2*n)/AL**2)*(box(abs(m))*tl+box(abs(l))*tm)
        for r,pair in total.items():
            u=[leading*derivative_bounds(j,n,r,k) for k in range(4)]
            v=[sum((v*derivative_bounds(m,n,r,k) for m,v in pert.items()),box(0))
               for k in range(4)]
            if r==AH:
                w=[u[k]+v[k] for k in range(4)]
                def er(k,l):
                    return w[k]*err[l]+w[l]*err[k]+err[k]*err[l]
                edge+=box(2)*GAIN_HORIZON*(box(F(n,2))*er(0,1)+er(1,2)/box(n))
            v=[x+e for x,e in zip(v,err)]
            def delta(k,l):
                return u[k]*v[l]+u[l]*v[k]+v[k]*v[l]
            pair[0]+=GAIN_HORIZON*(box(F(n,2))*delta(0,1)+delta(1,2)/box(n))
            pair[1]+=GAIN_HORIZON*(box(F(n,2))*(delta(1,1)+delta(0,2))+
                                  (delta(2,2)+delta(1,3))/box(n))
    for r,v in total.items():
        print("radius",r,"local mean quadratic error component",shown(v[0],10),"derivative",shown(v[1],10))
    print("edge normal correction",shown(edge,10),flush=True)
    return total[radius],edge


def certify_levels(local,edge):
    f,_=packet.device_coefficients()
    c={key:v*mode_transfer(*key,AL,AH,BR,K2) for key,v in f.items()}
    bands=((F(7,10),F(37,50)),(F(49,64),F(79,100)),(F(4,5),F(41,50)))
    ri,ro=bands[0][0],F(53,64)
    s=ro/AL
    speed=box(2)*local[0]+box(2/(1-s))*edge
    derivative=box(2)*local[1]+box(2/(AL*(1-s)**2))*edge
    di=speed/box(ri)
    dii=derivative/box(ri**2)+speed/box(ri**3)
    print("Hamiltonian error H_I",shown(di,8),"H_II",shown(dii,8))
    assert di.hi<box(F(3,10000)).lo and dii.hi<box(F(7,1000)).lo
    values={r:box(packet.LENGTH)*packet.averaged_twist(c,r)
            for r in {F(17,25),*(r for band in bands for r in band)}}
    base=F(17,25)
    twist=(values[ri]-values[base])/box((ri**2-base**2)/2)-dii
    print("uniform lower twist",shown(twist,6))
    assert twist.lo>0 and (values[ri]-di).lo>0
    for i,(left,right) in enumerate(bands):
        low,high=values[left]-di,values[right]+di
        # Any two points on a circle are at angular distance at most pi < 22/7.
        gap=low*box((right**2-left**2)/2)-box(F(22,7)*left)*speed
        assert gap.lo>0
        assert low.lo>0
        alpha=box(F(1,32))
        beta=box(F(1,2))
        if i==0:
            assert high.square().hi<alpha.lo
        elif i==1:
            assert low.square().lo>alpha.hi and high.square().hi<beta.lo
        else:
            assert low.square().lo>beta.hi
        print("level band",left,right,"angular speed",shown(I(low.lo,high.hi),6),
              "energy separation floor",shown(gap,8))


if __name__=="__main__":
    certify_levels(*first_stage())
