# A cold electron belt forces a normal-stress rise inside a flat magnetic wall

| Field | Value |
| --- | --- |
| ID | N-394 |
| Kind | Exact orbit comparison and finite-time momentum obstruction |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-285 operating readouts, N-290 electron occupation, N-350 canonical slab orbits and N-392 dense cold wall belt |
| Requires | A flat specular wall, a constant nonzero tangent magnetic field, zero electric field, positive collisionless kinetics and the specified N-392 material trace. The finite-time estimate uses a 5 T field, local neutrality, finite moments and a bulk scalar pressure at most 1.4 MPa. |
| Produces | Positive populations on orbits missing the wall cannot complete this belt to a current-free stationary slab. Maintaining its wall trace for 1.5 s is impossible even with a time-dependent interior under the stated momentum budget. |
| Status | The characteristic, boundary and momentum-balance reductions are manuscript proofs. The displayed integer and rational certificate encloses the belt integral. Lean verifies orbit algebra, the occupation/count implication, ion estimate and stress and time margins. |
| Last updated | 11 December 2026 |

The N-392 wall population has enough cold electrons to satisfy the 100 eV thermometers at pressures up to 1.4 MPa with gross incidence below 539 W/m². In a straight 5 T guide, its own cold electrons deliver **more normal stress 1.63 nm inside the plasma than all the particles deliver at the material**. Adding positive populations on orbits that miss the material can only increase the interior stress. At zero current this rules out a stationary collisionless collar of that depth, at any of the prescribed N-392 pressures. A time-dependent interior can store normal momentum for **less than 0.18 s after the first 8 ps** if the same trace is maintained and the bulk scalar pressure respects the 1.4 MPa ceiling. The statement concerns the dense belt and the narrow tangential pressure shells specified below. The N-350 gyrotropic populations have different wall data. [Dense wall trace](shaped-wall-gyrophase-density.md) · [Canonical slab construction](shaped-wall-gyrotropic-isobaric-slab.md)

## Which orbits reach a second plane?

Write \(x\ge0\), \(B=B_0 e_z\). Along a relativistic magnetic flight, \(p_y+qB_0 x,\ p_x^2+p_y^2,\ p_z\) are conserved. Specular reflection preserves them. At the wall write \((a,b,c)\) for momentum in units of \(r_0\), the N-392 inner belt radius. Orient the \(b\) axis separately for each charge so that \(d=|qB_0|x/r_0>0\). At depth \(x\) the same orbit has \(p_y/r_0=b-d\) in this orientation, and squared dimensionless normal momentum \(a^2+2db-d^2\). This last expression must be positive for a transverse crossing. Conversely, the circle of allowed momenta joins the wall to the section whenever it is positive, since the allowed \(x\)-values on an orbit form an interval. Both signs at the section connect to the same specular wall trace. For a homogeneous stationary trace every crossing therefore has a prescribed value of the density. For a time-independent trace imposed only since launch the conclusion holds for crossings reached within the elapsed time. [Canonical pressure and current in one-dimensional Vlasov equilibria, Harrison and Neukirch](https://arxiv.org/abs/0811.4604)

With \(f_w\) the physical wall density at momentum \(r_0(a,b,c)\), its contribution to the normal stress at the section is
\[
 \frac{r_0^5}{m}\int_{\mathbb R^3} f_w\,
 \frac{|a|\,\sqrt{(a^2+2db-d^2)_+}}{\gamma}\,da\,db\,dc .
\]
Indeed \(p_z\) is unchanged, \(p_y\) is translated, and the Jacobian for each sign of \(p_x\) is \(|a|/\sqrt{a^2+2db-d^2}\). This cancels one power of the normal momentum in \(p_xv_x\). Momentum at grazing has zero volume. A bounded measurable orbit population suffices for the change of variables. The normal stress of every remaining particle is nonnegative.

## The stress paid by the specified cold trace

Take \(n=4.4\times10^{22}\ {\rm m^{-3}}\), \(\tilde g=0.98(2/h^3)\), \(n=(4\pi/3)\tilde g r_0^3(1+3L)\), \(L=6\), and the stress unit \(U=4\pi\tilde g r_0^5/m_e\). Numerically \(U\simeq0.1440\) Pa and \(r_0\simeq4.346\times10^{-27}\ {\rm kg\,m/s}\). With \(r\) the dimensionless momentum radius, the sharp cold fill occupies \(r<e^6,\ w=|a|/r\le m(r)=\min(1,r^{-3})\). Its wall normal stress divided by \(U\) is bounded above by
\[
 \int_0^{e^6}r^4\frac{m(r)^3}{3}\,dr
 =\frac1{15}+\frac{1-e^{-24}}{12}<0.15 .
\]
At \(d=0.3\), keep only \(r\le16\) and momentarily omit \(1/\gamma\). Write \(b=r\sqrt{1-w^2}\cos\phi\). The visible stress divided by \(U\) has the lower bound
\[
 I=\int_0^{16} r^3 dr\int_0^{m(r)}w\,dw
  \int_0^\pi\sqrt{\big(r^2w^2+0.6r\sqrt{1-w^2}\cos\phi-0.09\big)_+}
                 \,\frac{d\phi}{\pi}>0.154 .
\]
The exact lower sum below gives \(0.15453215<I\). The stress bound with relativity restored is \(I/1.001\), since even the outermost cold electrons have \(K<11\) eV. The initial cold fraction exceeds \(0.999\) for all sufficiently large finite pressure-shell radii. Each full ion ball has radius \(R_i/r_0=(0.98\cdot19/2)^{1/3}<2.11\). Both ion balls together contribute less than \(0.0014U\) at the wall by the isotropic pressure \(4\pi g R_i^5/(15m_i)\), \(m_D>3600m_e,\ m_T>5300m_e\). The mixed high-energy shells contribute at most \(3P\,10^{-28}\) Pa there since \(p_xv_x\le10^{-28}p\cdot v\) on their support. The supporting spectra can have arbitrarily large finite momentum while their normal traction satisfies this bound.

Compact, positive, specular smoothing of the ideal fills in N-392 changes the two stresses by arbitrarily little. In wall coordinates the two weights are bounded on the cold compact support, including across the grazing boundary of the section. The same holds for each fixed finite shell. Choose the retuned smooth traces sufficiently close that the additional errors including the shell traction are below \(0.0003U\) on each side. The complete wall stress is at most \((0.15+0.0014+0.0003)U\). The guaranteed interior stress exceeds \((0.999\cdot0.154/1.001-0.0003)U\). Their difference exceeds \(0.0016U>0.00022\) Pa. The same close approximations retain the strict N-392 power, occupation and temperature margins. [SI constants](https://physics.nist.gov/cuu/pdf/JPCRD2022CODATA.pdf)

## Why a positive completion cannot absorb the stress

The collisionless momentum equation gives \(\partial_t g_x+\partial_x\Pi_{xx}=B_0j_y\), with \(g_x\) the particle momentum density. The same identity holds for tangential averages in a periodic slab even if the interior distributions vary in those directions. A stationary, current-free guide requires constant normal stress. Its material value also follows from the bulk under the requested neutrality, occupation and finite constant scalar pressure. On a wall-invisible orbit, in physical momentum units, \(p_\perp-p_y\le |qB_0|x\) after the charge-dependent orientation. Thus \(p_x^2\le 2|qB_0|x p_\perp\), and \(p_xv_x\le 2|qB_0|xc\). The electron spin cap bounds the number below any fixed momentum cutoff. Above it the increasing positive \(p\cdot v\) controls the count through the total scalar pressure. Neutrality bounds the number of D, T and fully stripped helium ions by the electron count. Invisible stress consequently tends uniformly to zero with \(x\). Visible stress tends to its wall value by dominated convergence in the orbit formula on the compact trace. This proves the contradiction even for arbitrary bounded-energy invisible populations without regularity at grazing.

For the finite-time claim keep the prescribed wall trace at all times and assume the same uniform bulk pressure ceiling. Use tangential homogeneity or normalized periodic tangential averages, the physical specular momentum flux at the wall and the local weak momentum equation with finite moments. Cold particles in the retained range traverse a full cyclotron orbit in \(2\pi\gamma m_e/(e|B_0|)<8\) ps at 5 T. Every crossing counted in the lower bound has thus seen the material by that time. Whenever \(j_y=0\), momentum stored in \(0<x<x_*=0.3 r_0/(e|B_0|)<1.7\) nm then per unit area decreases at a rate of at least \(0.00022\ {\rm Pa}\) by the integrated momentum equation.

A conservative inventory bound suffices. Below \(10^{-25}\ {\rm kg\,m/s}\) the spin volume contains fewer than \(3\times10^{25}\) electrons/m³. Above this momentum \(p\cdot v_e>10^{-20}\) J, so this electron count is at most \(3P/(10^{-20}\ {\rm J})\). Hence \(n_e<10^{27}\ {\rm m^{-3}}\) and the total charged count is below \(2\times10^{27}\ {\rm m^{-3}}\). For D/T/e/helium take \(m_s<7\times10^{-27}\) kg. The total kinetic energy density \(\mathcal E\le3P\), and \(|p|=\sqrt{2mK+K^2/c^2}\le\sqrt{2mK}+K/c\). Cauchy–Schwarz gives
\[
 |g_x|\le \sqrt{2m_{\max}n_{\rm total}\mathcal E}+\mathcal E/c
 <11000\ {\rm kg/(m^2\,s)} .
\]
The entire possible decrease of integrated momentum is therefore below \(2\cdot11000\cdot1.7\times10^{-9}\ {\rm Pa\,s}\). It cannot sustain the section excess for 0.18 s. A time-varying wall spectrum with the same three scalar readouts, collisional redistribution, a nonzero normal force, or a curved plasma boundary asks a different extension problem. In particular the witness identifies the low-energy **normal-stress distribution** as an additional design variable under the wall-power cap. [Lean orbit, stress and finite-residence checks](../../PlasmaLean/Design/CanonicalBelt.lean)

## Rational certificate for the section integral

On each radial bin \([a,b]\) keep the angular fraction \(m(b)\), split \(w\) into bins \([w,z]\), and split \([0,\pi]\) into 64 equal angles. Integrate \(r^3dr\) and \(w\,dw\) exactly. For the remaining square root, \(r^2w^2\) uses its lower endpoint. For positive cosine use the lower coefficient \(0.6a\sqrt{1-z^2}\), for negative cosine the upper coefficient \(0.6b\sqrt{1-w^2}\). The lower cosine is its value at the upper angle, bounded below by the Taylor polynomial through degree ten at \(22k/(7N)\) for \(k<N=64\). That argument is still below \(\pi\) and at least \(k\pi/N\). The alternating tail after degree ten is nonnegative in this range. The final angle has cosine \(-1\). The following standalone Python calculation uses integer square roots and exact fractions throughout; its output is the floor of \(10^8\) times the certified lower sum.

```python
from fractions import Fraction as F
from math import factorial, isqrt

N, S = 64, 10**9
def floor(x):
    return x.numerator // x.denominator

def root(x):
    return isqrt(floor(S*S*x))

cs = []
for k in range(1, N+1):
    t = F(22*k, 7*N)
    p = sum((-1)**j*t**(2*j)/factorial(2*j) for j in range(6))
    cs.append(max(-S, floor(S*p)) if k < N else -S)

value = F(0)
for l, h in [(0,1), (1,2), (2,4), (4,8), (8,16)]:
    for i in range(N):
        a, b = (l + F((h-l)*j,N) for j in (i,i+1))
        wmax = min(F(1), b**-3)
        for j in range(N):
            w, z = (wmax*F(v,N) for v in (j,j+1))
            base = floor(S*((a*w)**2-F(9,100)))
            low = floor(F(3,5)*a*root(1-z*z))
            high = 1 + floor(F(3,5)*b*(1+root(1-w*w)))
            s = 0
            for c in cs:
                beta = low if c >= 0 else high
                s += isqrt(S*max(0,base+beta*c//S))
            value += (b**4-a**4)*(z*z-w*w)*s/(8*N*S)
print(floor(10**8 * value))
assert value > F(154,1000)
```
