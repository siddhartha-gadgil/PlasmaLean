"""Rational intervals for the nonrelativistic 15 keV accepted D-T source in N-462 and N-469.
Run python3 scripts/circular/check_burn.py from the repository root.
All inequalities use exact integers or fractions. Floats are for display only."""
from fractions import Fraction as Q
from math import isqrt



def floor(y,z=10**8):
    return Q((y*z).__floor__(),z)


def ceil(y,z=10**8):
    return -floor(-y,z)


def sqrt_lo(y):
    """Lower bound on the square root in multiples of 10⁻⁸."""
    return Q(isqrt(y.numerator*10**16//y.denominator),10**8)


def sqrt_hi(y):
    return sqrt_lo(y) + Q(1,10**8)


def negative_exp(y):
    """Enclose exp(-y) using reciprocals of positive Taylor bounds."""
    assert 0<=y<30
    a=b=Q(1)
    for j in range(1,41):
        b *= y / j
        a += b
    return floor(1/(a+b*y/41/(1-y/42)),10**12),ceil(1/a,10**12)


def sample(a,b):
    """Bound the relative speed times the cross section in units of 10⁻²² m³/s."""
    def numerator(u):
        return 69270+745400000*u+2050000*u**2+52002*u**3
    def denom(u,v):
        return 1+Q("63.8")*u-Q(".995")*v**2+Q(".00006981")*u**3+Q(".0001728")*u**4
    assert denom(a,b)>0
    BG=Q('34.3827')
    J=Q('1.602176634e-16')
    kb=(numerator(a)-2*a**3)*negative_exp(ceil(BG/sqrt_lo(a)))[0]*sqrt_lo(2*J*a/Q("2.005e-27"))/(10**9*b*denom(b,a))
    kt=numerator(b)*negative_exp(floor(BG/sqrt_hi(b)))[1]*sqrt_hi(2*J*b/Q("2.001e-27"))/(10**9*a*denom(a,b))
    return floor(kb),ceil(kt)


def retained_helium():
    """Check the scalar steps in the ten-second proof of N-469."""
    eps=Q("0.00001")
    m,D,T,A,N=map(Q,("0.00034","3343.5837768","5007.3567512","6644.6573450","1674.92750056"))
    assert 2*eps*Q("16.9") < m
    assert (1-eps)**-3 < Q("1.000031")
    a,beta=T/(D+T),N/(A+N)
    assert Q("0.599")<a<Q("0.601") and Q("0.2013")<beta<Q("0.20133")
    assert a*a+(1-a)**2 < Q("0.522") and a**4+(1-a)**4 < Q("0.16")
    assert beta+(1-2*beta)*(D+T)/(A+N) < Q("0.802")
    assert Q(3540)<beta*17589<Q("3541.2")
    for mean in map(Q,("2.54","2.71")):
        u=mean+m
        cond=Q("1.000031")*(2*u*u+Q(".16")*(27-u*u)+Q(".362")*(26*u)**2/Q("337.5"))
        assert cond/(200*mean)<Q(".043")
    assert (1+m/Q("2.54"))/(1-eps)**2 < Q("1.0002")
    assert Q("41.2")+Q("1.0002")*(Q(".20133")*Q("48.5")+Q(".802")*Q("22.515"))<Q("69.1")
    assert Q("1.0002")*((Q(".20133")*42)**2+Q("1.5")*(Q(".802")*Q("15.01"))**2)<300
    x=Q(".43")
    z,zhi=negative_exp(x)
    assert z>Q(".65") and (1-z)/x<Q(".813") and (1/z-1-x)/x**2<Q(".581")
    m,b,c=map(Q,("69.1",".581","88.2"))
    assert c>b*(m+82) and m*Q(".813")+b*300/164<c*Q(".65")
    assert Q(3540,40)*(1-negative_exp(Q(20))[1]**2) > Q("88.4")
    r=Q(".005715")
    assert Q(".2")*r*z>Q(".00074")
    count=r*(1-zhi)/Q(".043")
    assert count>Q(".04644977")
    assert 17589*count/50>Q("16.34") and 3540*count-Q(191,40)>Q("159.65")
    assert Q("3569.1")*Q(".006775")/4<Q("6.05")
    assert Q("22.5")-Q("6.05")-Q("14.5")*Q(".06775")>Q("15.46")
    assert Q("5.35e-37")*10**20/Q("1.602176634e-16")*Q("1.1355")*sqrt_hi(Q("18.19"))<Q("1.62")
    assert Q(".9")*(3140*Q(".0029")-Q("1.62"))>1
    print("N-469 absorbed gain lower bound",floor(17589*count/50))


def check(step=16):
    """Use step panels per keV for the moment enclosures."""
    assert isinstance(step, int) and step > 0
    t0,t1=Q(15),Q("15.01")
    m1,m2=Q("1.128"),Q("1.13")
    assert m1**2*Q(22,7)<4<m2**2*Q("3.14")
    x=199/t1
    p=m2*(x+1)/sqrt_lo(x)*negative_exp(x)[1]
    q=t1*m2*(x**2+2*x+2)/sqrt_lo(x)*negative_exp(x)[1]
    assert p<Q(".00001") and q<Q(".003")
    print("tail upper",ceil(p),ceil(q))
    kk=lo=hi=k2=mE=pivot=Q(0)
    for i in range(8*step,90*step):
        a,b=Q(i,step),Q(i+1,step)
        kl,ku=sample(a,b)
        kk=max(kk,ku)
        wl=m1*sqrt_lo(a/t1)*negative_exp(b/t0)[0]/(t1*step)
        wu=m2*sqrt_hi(b/t0)*negative_exp(a/t1)[1]/(t0*step)
        if 9<=a<=b<=81:
            lo+=floor(wl*kl,10**10)
        left=wl*kl if 9<=a<=b<=81 else Q(0)
        pivot+=ceil((wu*ku if b>=Q("48.5") else left)*(b-Q("48.5")),10**10)
        hi+=ceil(wu*ku,10**10)
        k2+=ceil(wu*ku**2,10**10)
        mE+=ceil(wu*ku*(b+Q(3,2)*t1),10**10)
    print("N-469 signed upper bound",pivot)
    assert pivot<0
    lo -= 2*kk*p
    loss=(1-p)**2
    hi/=loss
    k2/=loss
    mE/=loss
    print("point max, avg lower, avg upper, second moment, incoming loss",*(round(float(x),7) for x in (kk,lo,hi,k2,mE)))
    print("Jensen coeff upper",float((hi+k2/lo)/200))
    # Also allow a uniformly close surrogate of error 10^-4
    delta=Q('0.0001')
    assert kk+delta<Q("16.9")
    assert lo-delta>Q("2.54") and hi+delta<Q("2.71")
    assert k2+(2*kk+delta)*delta<27 and mE+400*delta<191
    assert (Q(15,4)*t1**2/(1-p)-Q('22.5')**2)<340
    assert (Q('2.71')+27/Q('2.54'))/200<Q('.067')
    r=Q('.9')*Q('2.54')/400
    assert r*negative_exp(Q('.67'))[0]>Q('.0029')
    assert negative_exp(Q('.845'))[0]>Q('.42')
    b=r*(1-negative_exp(Q('.067')*Q('9.75'))[1])/Q('.067')
    assert b>Q('.04091')
    assert Q('.2')*17589>3500
    assert Q('.202')*(17589+400)+Q('.6')*402<3900
    assert Q('.2')*17587>59**2 and Q('.8')*402<18**2
    assert Q('.202')*17989<61**2
    rhi=Q('2.71')/400
    assert rhi==Q('.006775')
    assert Q('22.5')-rhi*Q('22.5')-3900*rhi/4>Q('15.7')
    assert 3900*rhi/4<Q('6.61')
    assert (Q('22.5')+10*Q(191,400))/(1-20*rhi)<32
    assert Q('22.5')-sqrt_hi(340*(20*rhi)*(1-Q('.42')-20*rhi))/(1-20*rhi)>Q('17.1')
    brem=Q('5.35e-37')*10**20/Q('1.602176634e-16')
    assert Q('.9')*brem*(1-20*rhi)**2*sqrt_lo(10)>Q('.7')
    assert brem*(1+20*rhi)*sqrt_hi(Q(64,3))<Q('1.8')
    assert rhi*(Q('22.5')+2*32)<Q('.6')
    assert 3100*Q('.0029')-Q('1.8')-Q('.6')>Q('6.5')
    assert 3900*rhi+Q('.5')<27
    assert 3100*Q('.0029')-Q('1.8')-Q('.6')-Q('3.24')>3
    assert 17589*Q('.04091')>Q('13.08')*55
    assert 13689*Q('.0405')>10*55
    # Actual deposited power sent to electrons is 3400 per slowed alpha.
    # The kinetic excess above this + 22.5 in ash goes to a separate sink.
    assert (3900-3400-Q('22.5'))*rhi<Q('3.24')
    assert 3000*Q('.0405')-3400*rhi/4>Q('2.1')*55
    assert 3400*(Q('.04091')-rhi/4)-Q(191,40)>Q('2.33')*55
    print("accepted events lower bound at 9.75 s", floor(b))
    retained_helium()
    print("All rational inequalities passed")
    return kk,lo,hi,k2,mE


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("This interval checker requires assertions. Run without -O.")
    check()
