"""Rational outward checks. SI, broad CODATA 2022 brackets."""
from fractions import Fraction as F

e=F('1.602176634e-19')
c=299792458
ml,mh=F('9.1093e-31'),F('9.1095e-31')
epshi=F('8.8543e-12')
muhi=F('1.2567e-6')
gamma=30*e**4/(16*F('3.1416')*epshi**2)
assert F('1.05')**2*(2+F(1,900))**5 < 6**2
assert 9**2 < (2*F('.8'))**2 * 2**5
assert F('2.01')**5<6**2 and F('1.42')**2>F('2.01')
assert 1-F('1.42')/F('2.5')>F('.43')
audit=F('1.504')
assert audit**2>F('1.5')**2*F('1.001')**5
assert F('.43')**2*F('4.5')>F('1.5')*F('2.5')**3*F('1.001')*F(3,5)**3*F(2,5)**2
denom=F('.251')
assert (1+F(2,1800))*(1+F(1,1800))**10 <16*denom**2
BQ=33782*6*10**19
BR=18885*10**20
def lower(h,stress=100000,tesla=F('.1'),area=100):
    V=area*h
    J=tesla*area/(muhi*e)
    S=V*stress/ml
    return gamma*J**7/(denom*mh**2*V*S**5),J**2/(F('1.001')*S)
def limit(h,T,B,pressure):
    lo=F(0)
    hi=F(100000000 if pressure else 10)
    for _ in range(48):
        mid=(lo+hi)/2
        price=lower(h,mid)[0] if pressure else lower(h,100000,mid)[0]
        if (price*T>B)==pressure:lo=mid
        else:hi=mid
    return lo if pressure else hi
for width in ('1e-5','1e-4','.001','.01'):
    h=F(width)
    D,N=lower(h)
    print('Width m',width,'rate lower',int(D),'N lower',int(N))
    for T,B in ((20,BQ),(120,BR)):
        s=int(limit(h,T,B,True))
        u=int(limit(h,T,B,False)*10**6)+1
        print(T,'s, exposure s (approx)',float(B/D),'stress >',s,'Pa or effective jump <',u,'microT (distinct tests)')
        assert lower(h,s)[0]*T>B
        assert lower(h,100000,F(u,10**6))[0]*T>B
d,n=lower(F('1e-5'))
assert d>1126*10**27 and n>224*10**17
assert BQ<d*F('.000001801') and BR<d*F('.000001678')
d100=lower(F('1e-4'))[0]
assert d100>1126*10**21 and BQ<d100*F('1.801') and BR<d100*F('1.678')
for T,B in ((20,BQ),(120,BR)):
    d=max(i for i in range(100,300) if T*lower(F(i,10**6))[0]>B)
    print('width must exceed',d,'micrometres at T',T)
    assert T*lower(F(d,10**6))[0]>B
print('Passed exact exposure checks')
