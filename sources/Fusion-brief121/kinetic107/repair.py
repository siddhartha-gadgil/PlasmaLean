"""Recheck construction106 with the repaired radial-first collision cost.

The other tests are those of kinetic106/create.py. This is a complete
separate copy to leave all previous snapshots and replays unchanged.
See scratch/c107/repair.md. Use numerical SI unless marked otherwise.
"""
from flint import arb as A,ctx
ctx.prec=160
if not __debug__:raise RuntimeError('checks required')
def d(x):return A(str(x))
def tr(m):return A(str(m)+' +/- .01')
def sh(name,*ar):print(name,*(v.str(9) for v in ar))
el,D,T,H,N,P,J=[d('510.997').union(d('511.001'))]+[tr(x) for x in ['1875612.94500','2808921.13668','3727379.4118','939565.42194','938272.08943']]+[A(2808391).union(A(2808393))]
eps=d('8.85418e-12').union(d('8.85420e-12'))
e=d('1.602176634e-19')
j=1000*e
c=A(299792458)
pi=A.pi()
x=A(10)
y=A(11500)
M0=d('1.001')
E0=A(600000)
Fmax=A(180000)
B=d('5.60')+Fmax/c
U=d('1.5')
R=A(27);K=A(1700)
Gamma=2*pi*(e*e/(4*pi*eps))**2*15
rows=[(r,r*j/c**2,x/r,y/r,z,d(xi),d(eta)) for r,z,xi,eta in [(el,1,1,0),(D,1,.5,0),(T,1,.5,1),(H,2,0,1),(N,0,0,1),(P,1,0,1),(J,2,0,1)]]
Dlt=[d('.15'),d('.005'),d('.005')]
S=[];q=[];w=[]
for i,(_,m,t,tb,z,xi,et) in enumerate(rows[:3]):
    r=Dlt[i]
    facet=(r*r+2*t/A(1).exp()).sqrt()*2**d('1.5')*(1+15*(2*t)/8+15*(2*t)**2/16)
    S.append(facet)
    q.append((3*t+r*r).sqrt()); w.append((1+r*r).sqrt())

    sh('S q W',S[-1],q[-1],w[-1])

# Geometric compatibility of the entire taper family, incl. the halo cutoff
coef=eps*10000/(e*d('1e20'))
rmin=d('.198')
assert coef<d('5.54e-9')
assert 2*d('11.6')/d('.4')<60
assert d('11.6')*2*pi/d('.4')**2<460
assert d('11.6')*4*pi**2/d('.4')**3<7200
assert d('11.6')*8*pi**3/d('.4')**4+1000*7200<d('7.5e6')
assert 60/rmin<460
assert 1/rmin+1/4<6
assert 1/rmin**2+2/rmin/4+1/16<30
assert 2/rmin**3+3/(4*rmin**2)+2/(16*rmin)+1/32<400
assert 1/rmin<6
assert coef*(460+6*60)<d('.000005')
assert coef*(7200+6*460+30*60)<d('.00007')
assert coef*(d('7.5e6')+7200*6+60*460+400*60+6*(7200+6*460))<d('.05')
g=(-d('11.60')).exp()
assert d('.000009')<g<d('.00001')
assert d('.01').log()+d('11.6')>6
assert 8*g+d('1e-13')*250<d('.0001')
assert 2*(460/A(1).exp()).sqrt()+d('.01')+d('.0005')*60+d('.007')<R
assert 2*(460+920/A(1).exp())+10+d('.0005')*460+60*d('.007')+5<K
assert A(1)+d('.0005')+d('1e-13')<M0
assert d('1.3').sqrt()<d('1.15') and d('19.5').sqrt()<d('4.5')
for i,(_,m,t,tb,z,xi,et) in enumerate(rows):
    if i<3:
        assert (1-d('5.5')*t)**(-d('1.5'))<d('1.3')
        assert (1-d('11')*t)**(-d('1.5'))<d('1.5')
    if et>0:
        assert (1-d('5.5')*tb)**(-d('1.5'))<d('1.3')
assert d('.01')*U*(17+2*d('2.55'))<1
# Re-evaluate every reverse marginal including the broad triton incidence
def Z(m,t,up=True):
    r=t/m
    return (2*pi*m*t)**d('1.5')*(1+15*r/8+15*r*r/16 if up else 1)
gain={}
for t,pr,r,cap in [(T,H,N,d('2.1')),(D,T,P,d('2.55')),(D,J,N,d('2.55'))]:
    M=D+t
    defect=M-pr-r
    assert A(0)<defect<A(17590)
    for out,partner in [(pr,r),(r,pr)]:
        pref=d('.01')*cap*(defect/y).exp()*Z(out,y)/Z(D,x,False)
        cold=pref*Z(M,x*y/(y-x))/Z(t,x,False)
        mixed=pref*Z(partner,y)/Z(t,y,False)
        rate=cold*(U/2)**2+mixed*U*d('4e-8')/2
        gain[str(out)]=gain.get(str(out),A(0))+rate
assert len(gain)==5 and all(v<14000 for v in gain.values())

def block(lo,hi):
    nc=hi*d('1e20')
    tau=d('2.30e-12')*lo**d('-.44')
    re=d('.0001')/lo
    G=14000*hi
    b=16000*hi*tau
    delta=[A(0),tau*c*R,tau*c*R]
    # upper transfer coefficient lists
    # columns 0=1,1=s,2..4=a_i(s),5=F(s)
    A0=A(0)
    new=lambda:[A(0) for _ in range(6)]
    health=[new() for _ in range(3)]
    horizon=new()
    conv=new()
    for i,(_,m,t,tb,z,xi,et) in enumerate(rows):
        acc=z*e/(m*c)
        mag=z*e*B/m
        dr=acc*E0+10/c; drm=dr+acc*Fmax
        w0=U*xi+b*et
        broad=A(0)
        if i<3:
            di=Dlt[i]; g=delta[i]
            v=health[i]
            # streaming, gravity, static charge, gyro
            v[0]+=10*M0/(c*t)+U/di+c*re*(i==0)
            v[1]+=tau*c*c*K*(i>0)+g*(dr*(1/di+1/t)+mag)
            v[2+i]+=drm*(1/di+1/t)
            v[5]+=acc*(M0/t+g*(1/di+1/t))
            # wave kernel transport
            horizon[2+i]+=z*xi*q[i]
            # static residual and cold forces
            zz=z*xi
            p1=d('1.15')*(3*t).sqrt()
            p2=d('4.5')*t
            conv[0]+=zz*(2*c*re*p1*(i==0)+d('1.15')*M0*10/c)
            conv[1]+=2*zz*(tau*c*c*K*p2*(i>0)+g*(drm*(d('1.15')+p2/t)+mag*p1))
            conv[5]+=zz*d('1.15')*M0*acc
            conv[2+i]+=zz*(d('1.15')*q[i]*drm+d('1.15')*(3*t+di*di).sqrt()*(3*t).sqrt()*mag*2)
            # reference ion current and its curl
            conv[0]+=zz*c*R*t*(i>0)
            conv[1]+=zz*2*c*c*tau*K*t*(i>0)
        if et>0:
            horizon[1]+=z*b 
            conv[1]+=z*b*d('1.15')*(drm+mag)
        conv[0]+=z*d('2.6')*(G*et+xi*U+et*b)
        for jj,(_,mj,tj,tbj,zj,cx,cb) in enumerate(rows):
            k=Gamma*nc*(z*zj)**2/(m*m*c**3)
            eta=m/mj
            cut=d('.2') if not jj else d('.003')
            nj=(2*pi*tj)**(-d('1.5'))
            hj=1+cut**(-2)+4*pi*cut*nj
            D2=12*hj.sqrt()*k
            D1=2*(1+eta)*hj*k
            D0=(4*hj.sqrt()+8*pi*nj)*eta*k
            def strong(v):
                return D2*(1/v**2+1/v)+D1/v+D0
            weak=d('1.5')*(15*D2+3*D1)
            mass=U*cx+cb*b
            if et>0:
                broad+=mass*strong(tb)
            if i<3:
                til=strong(t)+D2*(2/t+3+1/di)/di+D1/di
                v[1]+=g*mass*til
                v[2+i]+=mass*til
                # The strong first-leg bound on M must be divided by L_i.
                # Use |z|^2/L_i, |z|/L_i <= 1 and 1/L_i <= 1/d_i.
                radial=D2*(1/t**2+1/(di*t))+D1/t+D0/di
                v[1]+=radial*M0*cb*b
                if jj<3:
                    f=radial*M0*cx*S[jj]
                    v[1]+=f*delta[jj]
                    v[2+jj]+=f
            # weak Q(h_i,P_j)+Q(initial_i,h_j)
            wt=z*weak
            conv[1]+=wt*(et*b*mass+M0*xi*cb*b)
            if i<3:
                conv[1]+=wt*xi*S[i]*g*mass
                conv[2+i]+=wt*xi*S[i]*mass
            if jj<3:
                conv[1]+=wt*M0*xi*cx*S[jj]*delta[jj]
                conv[2+jj]+=wt*M0*xi*cx*S[jj]
        if et>0:
            assert tau*(G+b*(broad+drm/tb+1))<b
    B0=e*nc*c*tau/eps
    mat=[[tau*v for v in row] for row in health]
    mat.append([B0*v for v in horizon])
    mat.append([B0*tau*v for v in conv])
    # dummy variables 1,s
    mat=[[d('1.02')*z for z in row] for row in mat]
    mat=[new(),[A(1)]+[A(0)]*5]+mat
    for i,p in enumerate(mat):
        p.append(A(int(i==5)))

    scale=[1,1,d('.01'),d('.10'),d('.10'),d('1e5'),d('1e6')]
    norm=max((sum(p[j]*scale[j] for j in range(7))/scale[i]).upper() for i,p in enumerate(mat))
    assert norm<59,norm
    sumv=vec=[A(1)]+[A(0)]*6
    for idx in range(1,121):
        vec=[sum(u*v for u,v in zip(row,vec))/idx for row in mat]
        sumv=[v+u for u,v in zip(sumv,vec)]
    assert all(v<d('1e-15')*s for v,s in zip(vec,scale))
    sumv=[v+d('1e-15')*s for v,s in zip(sumv,scale)]
    cut=pi*d('.80')**2*e*c*nc*sum(z*((xi*q[i]*t.sqrt()*sumv[i+2] if i<3 else 0)+et*b) for i,(_,m,t,tb,z,xi,et) in enumerate(rows))

    assert sumv[2]<d('.009') and all(v<d('.064') for v in sumv[3:5])
    assert sumv[5]<95000 and cut<76000
    assert delta[1]<d('.142') and b<d('4e-8')
    assert all(M0+w[i]*sumv[2+i]+delta[i]+2*b<U for i in range(3))
    peak=e*c*nc*sum(z*((xi*(q[i]*(3*t).sqrt()*sumv[i+2]+t*delta[i]) if i<3 else 0)+et*b) for i,(_,m,t,tb,z,xi,et) in enumerate(rows))
    assert peak<65000
    return [sumv[2],sumv[3],sumv[4],sumv[5],cut,norm,delta[1],b,peak]
def blocks(n=256):
    # no floating-point grid decisions
    bars=[A(10)**(-A(2)+2*A(ii)/n) for ii in range(n+1)]
    stats=[block(lo,hi) for lo,hi in zip(bars,bars[1:])]
    sh("maxima",*(max(v.upper() for v in o) for o in zip(*stats)))
    sh("high",*stats[-1])
    sh("low",*stats[0])
blocks()
# Local wave/collision estimate in the halo
nb=d('1e5'); tstar=d('1.8e-11');eh=d('1e-10')
tm=d('2.3e-12')*d('.01')**(-d('.44'))
assert d('1.74e-11')<tm<tstar
assert d('.813')+c*tstar<d('.82') and d('.801')+c*tstar<d('.807')
assert 2*pi*(el*j/c**2)/(d('2.5')*e)<d('1.45e-11')
a=d('1e-9'); bh=d('1e-17')
Zc=A(0);Pc=A(0)
for i,(_,m,t,tb,z,xi,et) in enumerate(rows):
    dr=(z*e*eh/m+10)/c
    mag=z*e*B/m
    w0=U*xi+et*bh
    wc=a*xi+bh*et
    C=A(0);Cc=A(0);W=A(0)
    for jj,(_,mj,tj,tbj,zj,cx,cb) in enumerate(rows):
        k=Gamma*nb*(z*zj)**2/(m*m*c**3)
        eta=m/mj
        cut=d('.2') if not jj else d('.003')
        nj=(2*pi*tj)**(-d('1.5'))
        hj=1+cut**(-2)+4*pi*cut*nj
        D2=12*hj.sqrt()*k
        D1=2*(1+eta)*hj*k
        D0=(4*hj.sqrt()+8*pi*nj)*eta*k
        def strong(v):
            return D2*(1/v**2+1/v)+D1/v+D0
        C+=strong(t)*(U*cx+bh*cb)
        Cc+=strong(tb)*(U*cx+bh*cb)
        W+=d('1.5')*(15*D2+3*D1)*(U*cx+bh*cb)*w0
    if xi>0:assert U*tstar*(C+dr/t+1)<a
    if et>0:assert tstar*(d('1.4e-11')+bh*(Cc+dr/tb+1))<bh
    Pc+=z*2*wc
    Zc+=z*(W+d('3.9')*(dr*w0+mag*wc)+d('2.6')*(w0+et*d('1.4e-11')))
wave=e*c*nb*tstar/eps*(Pc+tstar*Zc/2)
assert wave<eh
area=20*pi*pi*d('.80')
kin=area*c/4*nb*j*(6*(1+a)*x+15*bh*y)
em=area*eh*(B+eh/c)/d('1.256e-6')
vol=10*pi**2*d('.82')**2
grav=vol*d('1e20')*sum(m*10*c*(U*xi*(3*t).sqrt()+et*d('4e-8')) for _,m,t,tb,z,xi,et in rows)
sh('ns x.001, halo wave, face power k and em, gravity power',tm*d('1e12'),wave,kin,em,grav)
assert em<d('.08') and kin<12 and grav<600
# D-T power integrated over sub-bands
xlow=(D+T-H-N)*j*d('1.05e-22')*d('5e19')**2
z0=d('.022')
assert d('.142')*z0+d('.064')*(z0**2+d('.005')**2).sqrt()+d('.0005')<d('.006')
classpower=A(0)
for k in range(340):
    r=A(k+1)/1000
    u=d('11.6')*2*pi**2*(A(max(0,k+1-198))/1000)**3/(3*d('.4')**3)
    low=(-u).exp()-d('.006')
    assert low>0
    classpower+=xlow*low**2*10*pi**2*(2*k+1)/d('1e6')
classgain=classpower-600*100-d('12.08')*10000
sh('power, gain, low endpoint events',classpower,classgain,classpower*d('.0001')*tm/((D+T-H-N)*j))
# D-T and D-D upper and field energy
aout=d('2.30e-12')*vol*d('1e40')*d('1e-22')*(U/2)**2
draw=eps*vol*(E0*95000+A(95000)**2)
sh('D-T upper, D-D upper, total release, draw',17*aout,d('1.275')*aout,(17*17590+d('2.55')*4040)*aout*j,draw)
sh('initial field energy',eps*vol*E0*E0/2)
assert classpower>d('5.07e6') and classgain>d('4.89e6')
assert classpower*d('.0001')*tm/((D+T-H-N)*j)>3100
assert 17*aout<d('1.46e9') and d('1.275')*aout<d('1.10e8')
assert (17*17590+d('2.55')*4040)*aout*j<d('.0043')
assert 2*D-J-N<4040 and 2*D-T-P<4040
assert draw<39 and eps*vol*E0*E0/2<106
print('Verified the repaired construction106 comparison on every loading interval.')
