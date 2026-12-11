# Opposite ion streams reverse the first interior stress comparison

| Field | Value |
| --- | --- |
| ID | N-400 |
| Kind | Explicit material population and positive collisionless lift in a planar reference |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-285 operating readouts, N-392 electron belt and pressure shells, N-394 canonical orbit formula, N-395 pressure interpolation, N-398 shaped-layer momentum test |
| Requires | The N-392 density, specular material, a flat wall with constant tangent guide, and a change to the cold ion populations. The comparison uses the untruncated belt and all pressure shells. |
| Produces | A current-free neutral material spectrum with gross incidence below 580 W/m² and the prescribed pressure temperatures. At every tested near-wall section its complete wall-connected normal stress is more than 0.0015 Pa below its material normal stress. |
| Status | The explicit populations, characteristic lift and pressure comparison are manuscript results with an exact rational upper integral. Seven Lean theorems check branching, species supports, power, shell stress and the final margin. |
| Last updated | 11 December 2026 |

The inward impulse derived in N-398 depends on the shape of the cold *ion* distribution as well as the measured wall power and temperatures. Keep the electrons and the pressure-carrying shells of N-392. Give each cold ion species four equally populated momentum boxes. The two opposite tangential streams cancel each other's current at the material. Half the ions turn back before N-398's inner measurement section. The other half reach it with too little normal momentum to offset that loss. Combining these ions with **all** wall-connected electrons reverses the sign of the stress comparison at that section, with over 20 W/m² left below the operating cap. [Original material distribution](shaped-wall-gyrophase-density.md) · [Shaped-wall impulse test](shaped-wall-curved-belt-momentum.md)

## A smooth material trace with both tangential signs

Use the planar \(x\ge0\) geometry with \(B=B_0e_z,\ E=0\), and coordinates \(u=p/m_s\) in m/s. Write \(n=4.4\times10^{22}\ {\rm m^{-3}}\), \(n_D=n_T=n/2\). Each ion population is invariant under independent sign changes of the three momentum components. Its support is

| Species | \(\lvert u_x\rvert\) | \(\lvert u_y\rvert\) | \(u_z\) |
| --- | ---: | ---: | ---: |
| D | 13.9–14.1 | 260–266 | \([-20,20]\) |
| T | 11.3–11.5 | 260–266 | \([-20,20]\) |

The four choices of the first two signs have identical densities under these reflections. Finite-width smooth laws suffice. Each species' four open boxes have combined momentum volume \(192m_s^3\) in SI momentum units. Even for the lighter deuteron their capacity at \(g=2/h^3\) exceeds \(4.8\times10^{22}\ {\rm m^{-3}}\). A symmetric smooth cutoff equal to one except close to the edges can therefore be normalized to \(2.2\times10^{22}\ {\rm m^{-3}}\) strictly below \(g\). Each cold ion has raw pressure per particle below \(0.001\) eV. Its count times kinetic energy flux is bounded by the nonrelativistic expression, since \(K\le m_s|u|^2/2,\ |v_x|\le |u_x|\) and exactly half the energy is incident. The sum for D and T is at most
\[
 \sum_{s=D,T}\frac{n_s m_s}{4}\,a_{s,\max}
                  (a_{s,\max}^2+266^2+20^2)<42\ {\rm W/m^2}.
\]

Keep the N-392 electron cold belt with \(\tilde g=0.98g,\ L=6,\ 4.34\times10^{-27}<r_0<4.35\times10^{-27}\ {\rm kg\,m/s}\). Use compact symmetric smoothing with a gross-power error below 1 W/m², total cold electron material/section stress error below \(0.0002\) Pa as specified below, and material stress error alone below \(0.00002\) Pa. Its ideal full count costs less than 530 W/m². For each target \(P\) in N-392's \(480653\)–\(1400000\) Pa window, mix each cold law with its species' even, normal-grazing, large-radius pressure shell to reach raw pressure per particle \(P/(2n)<100\) eV. The N-395 extension below the rounded lower endpoint works as long as that target exceeds the cold values. Choose the shells sufficiently energetic that each cold fraction exceeds \(0.999\) for this whole range. All three mixed species retain exactly their stated counts and vanishing material currents. Charge neutrality and exact total scalar pressure \(P\) follow. With \(|p_x|/|p|\le10^{-14}\) on every shell, their total gross power is bounded by \((3/2)c\,10^{-14}P<6.3\ {\rm W/m^2}\). The complete trace is thus below **580 W/m²**. [Pressure matching throughout the gate](shaped-wall-core-pressure-window.md)

## Comparing complete wall-connected populations

Let \(d=e|B_0|x/r_0\). Test the whole dimensionless range
\[
 0.299\le d\le0.322 .
\]
This contains \(x=h=0.3r_0/(e|B_0|)\) and the entire band \(h\le x\le1.7\) nm in the frozen 4.9–5.1 T guides used in N-398. Orient the tangential coordinate so the squared normal momentum in units of the rest mass at the section is \(a^2+2\delta_s b-\delta_s^2\), where \(a=|u_x|\), \(b=u_y\) at the material and \(\delta_s=r_0 d/m_s\). A positive value gives both normal signs at the section. By N-394's Jacobian the total visible normal stress is the integral in wall coordinates of \(m_s a\sqrt{(a^2+2\delta_s b-\delta_s^2)_+}/\gamma_s\). The corresponding material weight is \(m_s a^2/\gamma_s\). [Canonical orbit and momentum Jacobian](shaped-wall-canonical-belt.md)

The stated interval gives \(0.386\le\delta_D\le0.421\) and \(0.258\le\delta_T\le0.281\) m/s. Uniformly on both boxes,
\[
 a^2<2\delta_s |b|,\qquad
 2\delta_s |b|\le(1.48^2-1)a^2 .
\]
The negative-\(b\) branch misses the section, while the positive-\(b\) branch has normal momentum at most \(1.48\) times its material value. Exactly half of each full cold material normal stress comes from either sign. Even using the full ion occupation at the section and only its minimum cold weight at the material, the ion stress decreases by at least
\[
 (0.999-1.48/2)\frac{2.2\times10^{22}}{1.001}
    \big[(3.33\times10^{-27})(13.9)^2+(4.99\times10^{-27})(11.3)^2\big]
 >0.0072\ {\rm Pa}.
\]
Here the denominator bounds the cold \(\gamma_s\). The material normal stress including all species stays below \(0.0511\) Pa, since the ideal electron contribution is at most \(0.15U\), \(U=4\pi\tilde g r_0^5/m_e<0.145\) Pa, and the unweighted full ion boxes contribute less than \(0.02926\) Pa.

For the full cold electron belt the ideal material stress exceeds \(0.1498U\), from the N-394 radial integral \([0.15-e^{-24}/12]/1.001\). The following interval upper bound for its ideal wall-connected section stress includes **both** tangential signs, all radial shells to \(e^6r_0\) and the entire depth range. Dropping \(1/\gamma\) in the positive section integrand only increases it. In units of \(U\) the upper bound is \(0.1861\). Thus even full cold occupation at the section versus \(0.999\) at the material costs at most
\[
 (0.1861-0.999\cdot0.1498)U+0.0002\ {\rm Pa}.
\]
The smoothing allowance is uniform in \(d\): in wall momentum coordinates the two stress weights are bounded on one compact momentum set for this compact interval of depths. Convergence in momentum \(L^1\) of the smoothed laws therefore controls section and wall simultaneously.

Each high-energy particle of radius \(r\) has \(|p_x|\le\varepsilon r,\ \varepsilon=10^{-14}\). Write \(\Delta=e|B_0|x\); on the high shells \(\Delta/r<1\). N-394's orbital stress weight is at most \((p\cdot v)\varepsilon(\varepsilon+\sqrt{2\Delta/r})\), including for orbits whose gyrophase changes the most. Consequently the visible stress of all pressure shells combined is below \(3P\varepsilon(\varepsilon+2)<10^{-6}\) Pa. Their material stress is nonnegative. Addition gives the strict uniform result
\[
 \Pi_{xx}^{\rm visible}(x)-\Pi_{xx}^{\rm material}<-0.0015\ {\rm Pa}.
\]

For every fixed target this is also the result of a positive stationary collisionless orbit population in the prescribed half-space guide. On every orbit intersecting the wall assign its given specular trace value, using \(p_z,\,p_x^2+p_y^2,\,p_y+qB_0x\); set its density zero on all wall-invisible orbits. These invariant populations satisfy collisionless transport and the prescribed wall condition, even across a jump on an invariant set. They preserve the occupation ceilings. The construction tests the wall-connected part of the momentum comparison throughout the stated band. Bulk charge, self-consistent Maxwell current, constant scalar pressure, other depths, reacting dynamics and transport between different prescribed targets are additional conditions.

## Uniform electron upper integral

Use the notation of N-394, with electron radius \(r\) in units of \(r_0,\ w=|p_x|/(r_0r)\) and \(m(r)=\min(1,r^{-3})\). Up to \(1/\gamma\) the integrand is \(r^3 w\sqrt{[r^2 w^2+2dr\sqrt{1-w^2}\cos\phi-d^2]_+}\) integrated against \(dr\,dw\,d\phi/\pi\) on \(0<w<m(r)\), \(0<\phi<\pi\). Beyond \(r=16\) the root is at most \(rw+\sqrt r\), since \(2d<1\). Integrating to infinity bounds the omitted tail by \(1/(12\cdot16^4)+1/(3\cdot64)\). On \([0,16]\) enclose the positive root on each cell from above using the largest allowed angular width \(m(a)\) at the left radius \(a\). For a positive cosine upper bound use the upper bound on \(2dr\sqrt{1-w^2}\), and for a negative one use its lower bound. Integrate \(r^3dr\,w\,dw\) exactly. The degree-twelve cosine polynomial bounds cosine above on \([0,\pi]\), by the sign of the alternating tail. Evaluating at \(3.14159k/N\le\pi k/N\) also bounds the cosine of every angle in the cell from above. The standalone exact certificate prints upper bounds \(18082011\) and \(18602972\) in units of \(10^{-8}\), before and after the exterior tail. [Lean checks of the operating and stress margins](../../PlasmaLean/Design/SkippingIonTrace.lean)

```python
from fractions import Fraction as F
from math import factorial, isqrt

def floor(x):
    return x.numerator // x.denominator

def ceil(x):
    return -floor(-x)

N, S = 64, 10**9
def root(x):
    return isqrt(floor(S*S*x))

cos_upper = []
for k in range(N):
    t = F(314159*k,100000*N)
    p = sum((-1)**j*t**(2*j)/factorial(2*j) for j in range(7))
    cos_upper.append(min(S,ceil(S*p)))

value = F(0)
for l, h in [(0,1), (1,2), (2,4), (4,8), (8,16)]:
    for i in range(N):
        a, b = (l+F((h-l)*j,N) for j in (i,i+1))
        wmax = 1 if a <= 1 else a**-3
        for j in range(N):
            w, z = (wmax*F(v,N) for v in (j,j+1))
            base = ceil(S*((b*z)**2-F(299,1000)**2))
            small = floor(F(598,1000)*a*root(1-z*z))
            big = ceil(F(644,1000)*b*(1+root(1-w*w)))
            s = 0
            for c in cos_upper:
                beta = big if c >= 0 else small
                term = base - ((-beta*c)//S)
                s += 1+isqrt(S*max(0,term))
            value += (b**4-a**4)*(z*z-w*w)*s/(8*N*S)
tail = F(1,12*16**4) + F(1,3*64)
print(ceil(10**8*value), ceil(10**8*(value+tail)))
assert value+tail < F(1861,10000)
```
