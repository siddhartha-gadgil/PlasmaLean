# How much can an isotropic fuel core burn without replenishing its velocity distribution?

With equal initial D and T densities \(n_0=5\,10^{19}\ {\rm m^{-3}}\), a compact isotropic fuel preparation can consume **over 3% of each species in 16 s** in the collisionless transport model with a physical energy-dependent D–T reaction loss. Both ion pressure temperatures can be set to 10 keV initially. The rate bound follows each surviving speed distribution. Under the separately specified whole-cycle electrical ledger below, neutron energy alone clears a positive target of **16 kJ per cubic metre of the full loaded volume**. The existing dilute result gives positive production of order \(n_0^2\) for an unevaluated small-density range. Here the density is prescribed, depletion is included and the lower rate remains valid at every time in the homogeneous reference. [Earlier dilute reacting pulse](dilute-reacting-pulse.md) · [N-226 wall-incidence comparison](../../theory/nominal-winding-and-wall-incidence.md)

## A reaction history in the curved vacuum guide

Use local orthonormal relativistic momenta. Write \(\mathcal K(p,p')=v_{\rm M}\sigma(E_{\rm cm})\), where \(v_{\rm M}\) is the Møller flux factor, \(\sigma\) the microscopic total cross section, and \(E_{\rm cm}\) the CM kinetic energy above the rest energy of the two incident ions. Each D or T ion disappears at its momentum-specific frequency. For example,
\[
\partial_t f_D(t,p)=-f_D(t,p)\int \mathcal K(p,p') f_T(t,p')\,dp' .
\]
Give each event one neutron and one alpha with the two-body relativistic momenta sampled from the same normalized, rotation-covariant CM angular law. The alpha carries charge \(+2e\), so the **reaction source is charge neutral**. Keep the alpha population and its current in Maxwell's equations. In this model electrons have no reaction source, and products have no secondary nuclear or elastic interactions during the production interval. [Reaction kinematics and the two linked product marginals](dilute-reacting-pulse.md) · [Measured D–T cross sections, Jarmie, Brown and Hardekopf](https://doi.org/10.1103/PhysRevC.29.2031)

There is a global-by-time spatially homogeneous solution of this reaction system. On compact incident support with bounded continuous kernel, the fuel reaction operator is locally Lipschitz in \(L^1\). Its multiplicative integrating factor preserves positivity and pointwise domination by each initial spectrum. The two \(L^1\) masses are nonincreasing, so the solution continues. At finite times a nonempty initial density remains positive since its loss frequency is bounded. For a smooth kernel on the compact support, differentiation of the integrating factor gives finite smooth fuel norms on each finite interval. The two product source **measures** are the positive pushforwards of precisely these losses. A smooth angular law and a smooth acceptance cut away from zero relative energy, equal to one on \([14.6,31]\) keV, give a smooth product-density variant by the change of variables in the earlier construction. This acceptance covers the bands used here. Its lower bound is also valid for the full nonnegative microscopic reaction cross section, subject to the stated kernel regularity.

Rotation covariance and uniqueness preserve isotropy of both surviving fuel distributions and of the product marginals, including any lab-energy spread. In the homogeneous reference all charged currents vanish, charge remains zero and \(E=0,\ B=H(x)\) satisfies Maxwell's equations for any static vacuum guide \(H\). The Lorentz vector \(v\times H\) annihilates any radial momentum distribution. The two fuel masses obey \(n_D=n_T=n\) and \(-n'=R(t)\), the binary rate per unit volume. The alpha and neutron event counts per unit volume both equal \(n_0-n(t)\), counting escaped neutrons where appropriate.

This has two spatial realizations on the shaped device.

* For the N-238/N-239 core preparation, prescribe homogeneous charged spectra and \(H\) initially throughout the filled plateau. Local uniqueness and speed at most \(c\) identify the homogeneous reacting solution on every unaffected backward cone. Points farther than \(cT\) from the initial transition retain it through \(T\). A fixed smooth template under sufficiently large dilation can give such a subvolume of at least 95% of the charged startup volume. Applying this to a **global reacting device history** requires existence through the pulse for its transition and exterior. Fusion introduces a source in the planar transition of order independent of geometric dilation. A widened, smooth current layer now gives such a global finite-time reacting solution after sufficiently large dilation for a fixed seed and fixed spectra. The available current and physical clearance must allow that dilation. [Reacting continuation and its hypotheses](reacting-curved-layer.md) The 4 m reference launch result supplies neither this clearance nor a blanket. [N-239 nonreacting comparison](tilted-curved-kinetic-pulse.md)
* A fully homogeneous charged fill in the same bounded vessel with ideal specular charged reflection gives an exact global alternative. Radial charged distributions satisfy the specular law on every smooth wall and produce zero Maxwell current. Freely streaming neutrons with zero incoming boundary data can be integrated along rays from their spatially uniform source. They have no electromagnetic backreaction. Their local density near the wall can differ from the homogeneous infinite-space value. This alternative puts hot plasma at the wall. It has the direct kinetic incidence of a uniform fill and replaces the tilted branch's vacuum exterior and pressure interface. A truly specular charged wall at these energies is an idealization. [Wall incidence and energy-only isotropic plasmas](wall-momentum.md)

## A lower bound on the angular mean of the microscopic kernel

Choose smooth radial D and T distributions supported at speeds in \([1.19,1.21]\) and \([0.97,0.99]\) respectively, in \(10^6\,{\rm m/s}\). For relativistic pressure the moment per particle is \(\langle m\gamma |v|^2\rangle/3\). The 10 keV value lies strictly between its values at the two endpoints for each species. Mixing two interior smooth bumps bracketing it prescribes exactly that moment. Two independent isotropic directions have relative-angle cosine \(u\) uniform on \([-1,1]\). Every populated pair of speeds obeys the following bounds throughout its indicated angular bin. The last column contains the assumed **physical** cross-section floors, with 1 barn equal to \(10^{-28}\,{\rm m^2}\).

| Relative-angle cosine | Lower \(v_{\rm M}\), \(10^6\) m/s | Lower \(E_{\rm cm}\), keV | Lower \(\sigma\), barn |
|---|---:|---:|---:|
| \([-1,-0.75]\) | 2.01 | 25.4 | 0.80 |
| \([-0.75,-0.50]\) | 1.86 | 21.8 | 0.50 |
| \([-0.50,-0.25]\) | 1.70 | 18.2 | 0.27 |
| \([-0.25,0]\) | 1.52 | 14.6 | 0.12 |

All incident CM energies are below 31 keV. Each row requires \(\sigma(E)\) above its stated floor from the listed lower \(E_{\rm cm}\) through 31 keV. The following gives a reproducible conservative check against the Bosch–Hale microscopic fit, separately from the empirical claim about the actual reaction. [Bosch and Hale, *Nuclear Fusion* 32 (1992)](https://doi.org/10.1088/0029-5515/32/4/I07) · [Cross-section coefficients, Table 3](https://pure.mpg.de/rest/items/item_2131598/component/file_2131597/content#page=33)

Let \(A(v,w,u)=v^2+w^2-2vwu\), \(c=299792458\ {\rm m/s}\), \(m_s\) be the CODATA nuclear rest masses and \(\mu=m_Dm_T/(m_D+m_T)\). Then \(v_{\rm M}^2=A-(vw/c)^2(1-u^2)\). For the CM energy put \(h=\gamma_D\gamma_T(1-vwu/c^2)-1\). The exact expression is \(2\mu c^2h/[1+\sqrt{1+2\mu h/(m_D+m_T)}]\). In particular \(\mu c^2h/(1+h/8)\le E_{\rm cm}\le\mu c^2h\). On the backward hemisphere \(A\) and \(h\) increase with both speeds and with \(-u\). The rational check below uses \(1+t/2\le(1-t)^{-1/2}\le1+t/2+t^2\) for \(0\le t\le0.01\), as follows by squaring. [CODATA rest masses, p. 48](https://physics.nist.gov/cuu/pdf/RevModPhys.97.025002.pdf#page=48)

Bosch–Hale give \(\sigma_{\rm mb}=S(E)/[E\exp(34.3827/\sqrt E)]\), with \(E\) in keV. After dividing both rational polynomials defining \(S\) by \(E\), the numerator is \(69270/E+745400000+2050000E+52002E^2\), and the denominator is \(D(E)=1/E+63.8-0.995E+0.00006981E^2+0.0001728E^3\). On each \([a,31]\) the denominator is positive and convex, hence bounded above by its largest endpoint. Dropping the positive \(69270/E\) term and evaluating the remaining numerator at \(a\) gives a uniform lower bound for \(S\). The Gamow factor \(1/[E\exp(34.3827/\sqrt E)]\) is increasing on this interval by its logarithmic derivative. The following standalone Python uses exact rational inequalities and a geometric tail for the exponential. The four fit values exceed the assumed physical floors by at least 5%. This is a fit comparison under the published coefficients, without a statistical assertion about model error.

```python
from fractions import Fraction as F
from math import factorial

c, e = F(299792458), F("1.602176634e-16")
v0, v1, w0, w1 = map(F, (1190000, 1210000, 970000, 990000))
t, s = (v1/c)**2, (w1/c)**2
hi = (1+t/2+t*t)*(1+s/2+s*s)*(1+v1*w1/c**2)-1
assert F("2.006e-27")*c*c*hi/e < 31

def D(x):
    return 1/x+F("63.8")-F(".995")*x+F(".00006981")*x*x+F(".0001728")*x**3

rows = [("-.75","25.4","2.01e6",".80","6.83"), ("-.50","21.8","1.86e6",".50","7.37"),
        ("-.25","18.2","1.70e6",".27","8.06"), ("0","14.6","1.52e6",".12","9")]
for row in rows:
    u, a, speed, sigma, x = map(F,row)
    assert v0*v0+w0*w0-2*v0*w0*u-(v1*w1/c)**2 >= speed**2
    lo = (1+(v0/c)**2/2)*(1+(w0/c)**2/2)*(1-v0*w0*u/c**2)-1
    assert F("2.004e-27")*c*c*lo/((1+hi/8)*e) >= a
    assert F("34.3827")**2 <= a*x*x
    # The tail starts at power 41 with successive ratios at most x/42.
    exp_upper = sum(x**j/factorial(j) for j in range(41)) + x**41/factorial(41)/(1-x/42)
    S_lower = (745400000+2050000*a+52002*a*a)/max(D(a), D(F(31)))
    assert S_lower/(1000*a*exp_upper) > F("1.05")*sigma

# Individual pressure moments and kinetic-energy caps for the stopping-time variant.
for mlo, mhi, vlo, vhi, floor in [
    ("3.34358377e-27","3.34358379e-27",1202000,1204000,"10.05"),
    ("5.00735674e-27","5.00735677e-27",983000,984000,"10.06"),
]:
    t = (vhi/c)**2
    gamma_hi = 1+t/2+t*t
    assert F(mlo)*vlo**2/(3*e) > F(floor)
    assert F(mhi)*vhi**2*gamma_hi**2/((1+gamma_hi)*e) < F("15.14")
```

Each bin has probability \(1/8\). The four disjoint interiors yield, at every occupied pair of speeds,
\[
\overline{\mathcal K}\ge
\frac{2.01(0.80)+1.86(0.50)+1.70(0.27)+1.52(0.12)}{8}\,10^{-22}
=3.97425\,10^{-23}\ {\rm m^3/s}=:k .
\]
Multiplicative reaction loss never widens either fuel's speed support. Integrating the angular floor against the instantaneous two radial particle measures gives \(R(t)\ge k n(t)^2\), even though each spectrum changes with time. With \(f=n/n_0\), integration of \((1/f)'\ge kn_0\) gives
\[
1-f(T)\ \ge\ \frac{kn_0 T}{1+kn_0 T}.
\]
At 16 s the right side exceeds \(0.0308\). The result uses molecular chaos in the unlike-species binary reaction operator. Coulomb scattering, slowing down and other velocity-changing processes can move particles out of the occupied bands. At nominal density, a comparison with a collisional plasma would require a time-resolved lower bound on the population remaining in suitable speed intervals. A temperature moment alone cannot supply it.

### A stopping time with maintained ion and electron temperature floors

Choose D speeds in \([1.202,1.204]\,10^6\) m/s and T speeds in \([0.983,0.984]\,10^6\) m/s. These are smooth nonthermal spectra slightly above the previous nominal moments. Every occupied D momentum contributes more than 10.05 keV to \(\boldsymbol p\cdot\boldsymbol v/3\), and every T momentum more than 10.06 keV. Each ion's kinetic energy is below 15.14 keV on those narrower supports. These endpoint comparisons follow from the same mass intervals, \(p\cdot v=m\gamma v^2\) and \(K=(p\cdot v)\gamma/(\gamma+1)\). Thus the **mean** kinetic pressure temperature of both surviving ion populations remains at least 10 keV even under selective depletion. Electrons have fixed 10 keV mean pressure temperature. Along this preparation a startup pressure slightly above the all-species exact 10 keV value is required at the same densities.

Stop counting production at the first time \(t_*\) with \(n(t_*)=0.97n_0\). The survival fraction is continuous and strictly decreasing because \(k>0\) and both populations stay positive. The 16 s bound therefore gives a unique \(0<t_*<16\) s. Through the entire gate \([0,t_*]\), each fuel density is at least \(4.85\,10^{19}\ {\rm m^{-3}}\), electron density is \(10^{20}\ {\rm m^{-3}}\), and the core has exactly the reaction count used in the electrical estimate below. The three temperature floors also hold on this entire interval. Using the same electron spectrum, startup is below \(2(15.14)+2(15.3)=60.88\) keV per original pair. The operating clock for this statement is the predeclared first-passage rule. It provides the core temperature, species inventory and event-count parts of a maintenance predicate. It does not provide a 97% density guarantee out to a preassigned 16 s, or a wall-incidence, collisional or electrical qualification over collection and dwell.

## What belongs to the electrical cycle

Let \(N=n_0V\) be the number of initially loaded pairs used to charge the **entire** startup inventory. Take \(V\) as the uniform full-fill volume or normalize the causal-core geometry to a loading with that inventory. Require a homogeneous participating volume at least \(0.95V\). For the finite causal-dilation case, any nonparticipating plasma and every other startup store must still fit the following draw bound.

* Each reacting lab fuel particle has kinetic energy below 60 keV on these supports. The relativistic two-body bounds give each born neutron at least 12 MeV and speed above \(0.15c\). Count at least 95% of this lower neutron energy as useful blanket heat and convert 40% of that heat to gross electricity. For a finite vessel, every free ray hits the wall within \({\rm diam}(\Omega)/(0.15c)\) of its birth. This bounds first incidence when neutrons stream freely until first exit. Blanket capture and conversion require separate efficiencies. [Two-body bounds and nuclear masses](dilute-reacting-pulse.md)
* Give the electrons total density \(2n_0\) and 10 keV pressure temperature, with compact speeds and \(\gamma_e\le1.04\). Such a shell exists since \(m_e c^2(\gamma-1/\gamma)\) crosses 30 keV below this limit. For any species the ratio of kinetic energy to \(p\cdot v\) is \(\gamma/(\gamma+1)\). Thus both fuel shells have mean kinetic energies below 15.001 keV per ion and electrons below 15.3 keV each. Startup kinetic stock is below 61 keV per initial pair. At least 50% heater efficiency bills at most 122 keV per pair for this stock. Charge all other cycle draw, including preparation of the nonthermal spectra, blanket operation, dwell loads and restoration of initial stores, to a budget of at most another 5 keV per pair.

With one energy unit of keV per initially loaded pair, credited gross is at least \(0.95(0.03)(0.95)(0.40)(12000)=129.96\), versus at most \(122+5=127\) drawn. The strict lower margin of 2 keV per initial pair is over \(16000\,{\rm J/m^3}\) for the declared loading. The paid-draw cap and lower capture/conversion efficiencies are proposed sufficient conditions. They have no device certification. The production gate is 16 s. In the large-dilation core, a causal buffer wider than \(cT\) actually precludes those core neutrons from arriving during that gate. Their flight, thermal conversion time and subsequent facility draw belong to the **complete cycle**. No alpha-heating or initial magnetic-energy credit occurs in this ledger.

The formal module proves the angular integral, the pair-measure inequality, the time-dependent depletion lower bound and the positive whole-cycle target under its stated accounting and independent maintenance hypothesis. The note supplies the microscopic kinetics, compact supports, source comparisons and the distinct global-boundary cases. [ReactingCorePulse.lean](../../../PlasmaLean/Design/ReactingCorePulse.lean)
