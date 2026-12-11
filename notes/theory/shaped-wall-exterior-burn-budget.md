# How much exterior fusion pays for a pressure-matched vessel?

| Field | Value |
| --- | --- |
| ID | N-414 |
| Kind | Whole-device charged-energy and tritium balances, finite-pulse gain obstruction and compact static stress test |
| Addresses | G-1, G-2, G-4, G-8, G-10, Q-39 |
| Depends on | N-220 shaped harmonic guide, N-258 charged product law, N-274 compact stress test, N-275 causal hot core, N-285 absorbed gain and startup, N-395 thermal defects, N-404 burn ceiling and increments, N-409 arbitrary-measure energy bound |
| Requires | The nominal protected homogeneous hot core, an identified whole-device charged energy account and the specified gain calibration. The fuel examples assume elastic enclosure, no external tritium or additional energy source, and the stated spatial loading. The field-distance conclusion assumes scalar static weak stress balance on the inner bore. |
| Produces | A necessary exterior event count or pressure drop at the target gain, a fuel-separated layout excluded at every operating prefix, and current and field-distance requirements for changing the equilibrium. |
| Status | The physical balance, microscopic inputs, geometry and stress reduction are manuscript results. Lean checks the arbitrary-measure exterior energy bound, finite-pulse rejection and numerical implications. |
| Last updated | 11 December 2026 |

The original harmonic guide can support only spatially constant pressure in a connected static scalar equilibrium. Paying for that pressure throughout the gas gives a test even when the net material loss is zero and the exterior particles move in arbitrary directions. In one explicit fuel-separated layout, the **whole-device absorbed gain is below 1.534 on every positive prefix through 1.5 seconds**. The target is 1.69. The bound allows every exterior triton to fuse. Increasing the protected hot radius to \(0.95\ell\) reverses this gain test. That layout clears 1.935 at the endpoint with its full pressure-loaded startup and zero auxiliary input, conditional on the protected core history. [Native finite-pulse rejection and wide-core gain](../../PlasmaLean/Design/ExteriorBurnBudget.lean) · [Original pulse and calibration](shaped-wall-protected-pulse-performance.md)

## Charge the actual reactions on the two sides of a protected cut

Use a fixed hot toroidal region of volume \(V_h\) inside the homogeneous N-404 history. Let \(n_0=5\times10^{19}\ {\rm m}^{-3}\) be the initial pair density and \(e_k=1.602176634\times10^{-16}\) J the energy of one keV. Divide all counts by \(n_0V_h\), all energies by \(n_0V_h e_k\), and write \(\beta=V_o/V_h\) for the exterior volume ratio. On the same prefix \([0,t]\), \(b\) and \(y\) are the hot and exterior accepted D–T event counts in these units, respectively. Write \(H=3p_h/(2n_0e_k)\) and \(O=3\bar p_o/(2n_0e_k)\) for the hot moment and the volume-mean exterior moment at \(t\). Pressure is one third of the actual lab-frame kinetic stress trace. The scalar equilibrium identification is an additional physical requirement.

N-404 gives \(0\le b\le b_*=0.024942126161\), \(\theta\le15+605b<30.1\) keV. Write the actual hot moment as \(H=U_h-D_h\), with \(D_h\) the sum of the defects \(K-p_{\rm mom}\cdot v/2\). Under the original isotropic conditional CM emission and accepted parent cuts, N-258 gives \(U_h\ge U_{h,0}+3020b\), and the defect of the newborn alpha is at most 6.1 keV. The two removed parents have nonnegative defect. At every earlier time, the thermal defect of an electron is at most \(15\theta^2/(8m_e-6\theta)<3.5\) keV and each ion has defect below 0.005 keV. At most two electrons and 2.025 ions per initial pair is a loose upper count. The unit-rate BGK integral, bounding the surviving launch defect by \(D_{h,0}\), therefore gives
\[
 D_h\le D_{h,0}+(2\cdot3.5+2.025\cdot0.005)(1-e^{-t})+6.1b .
\]
The initial half trace is exactly \(U_{h,0}-D_{h,0}=90\). Using \(1-e^{-t}<0.8\) gives \(H\ge84+3013b\). Keeping the same \(b\) in this lower bound and in the released fusion energy is important. [Core energy and defect estimates](shaped-wall-full-buffer-tracking.md) · [Thermal defect bounds](shaped-wall-coupled-collisional-burn.md)

Let \(S\) be the actual billed absorbed startup plus auxiliary energy. The complete initial charged kinetic stock and the external work delivered to that stock during the pulse must appear in its energy account. Let \(W\) upper-bound any additional signed energy delivered to particles from reservoirs outside this bill. Fixed-wall particle losses and unrecovered outputs can be discarded on the nonnegative side. For self-consistent fields initialized at the harmonic field with zero electric field, a perfectly conducting fixed wall and fixed meridional magnetic flux give
\[
 \int_\Omega \bigl(|B|^2-|B_{\rm initial}|^2\bigr)=
 \int_\Omega |B-B_{\rm initial}|^2 .
\]
This follows by integrating the harmonic potential against the fluxless solenoidal difference on the cut vessel. The magnetic and electric storage changes together are nonnegative. The same energy test holds for the purely magnetic prescribed-guide model since the magnetic force does no work. With externally driven fields, deposited neutron energy, extra fueling energy or released stored energy outside these hypotheses, keep the corresponding signed term in \(W\) unless already billed in \(S\). The model here has freely escaping neutrons and no neutron-to-charge heating. Use regular solutions with the stated count and energy balances. The unforced Vlasov–Maxwell global balance and the harmonic-field decomposition supply separate precedents for the two identities. [Cut-flux proof on this vessel](shaped-wall-pressure-energy-rigidity.md) · [Cantarella, DeTurck and Gluck](https://www2.math.upenn.edu/~deturck/Hodge1.pdf) · [Sospedra-Alfonso](https://arxiv.org/abs/0910.3956)

The signed fluxes of hot charged energy and of each hot species' particles vanish across this fixed cut. Their integrands are odd in momentum on the maintained radial solution. With \(E=0\) in the protected core, the change of its charged energy equals the **actual net charged reaction source** inside it. Subtract this identity from the device's charged plus field energy balance, keeping the paid initial hot loading. For an exterior birth the expected **net** increase of charged energy, including removal of both parents, is at most 3562 keV by the N-404 CM cancellation, conditional on each accepted incident pair. This applies to an arbitrary angular distribution of the exterior parents under the same conditional isotropic emission law. Every exterior massive particle costs at least \(p_{\rm mom}\cdot v/2\) in kinetic energy, so its exterior energy integral costs at least \(\beta O\). With \(U_{h,0}\ge90\) the result is
\[
                    90+\beta O\le S+3562y+W .                 \tag{1}
\]
This permits internal heat and particle transport in the exterior. Exterior tritium count balance, nonnegative final inventory and zero net flux across the hot cut also give \(y\le N_{T,o}(0)/(n_0V_h)\) plus net exterior fueling, for a vessel with no other tritium production. [Exterior arbitrary-measure mass-shell bound](shaped-wall-buffer-energy-defect.md) · [Protected homogeneous comparison](shaped-wall-causal-burn.md)

## What must change at gain 1.69?

The specified event calibration counts at most \(17589(b+y)\) toward total fusion release. Hence the target requires
\[
 1.69[90+\beta(84+3013b)]-17589b
 \le (17589+1.69\cdot3562)y+1.69[W+\beta(H-O)].             \tag{2}
\]
These statements use the actual terminal pressure trace. If scalar equilibrium holds only almost everywhere in time, continuity of the measured moment and energy histories gives the endpoint inequality by passage to the limit.
With \(\beta\ge1.27\), \(W=0\), and \(\bar p_o=p_h\), the left side is smallest at \(\beta=1.27, b=b_*\) after bounding the positive pressure from below at that volume. **More than 0.00232 exterior births per initially loaded hot pair** are necessary. Allowing even 0.001 such births bounds gain strictly below **1.582**. At matched pressure the same stock requires over **18.56 keV per initial hot pair** of additional energy outside the billed accounts to reach the target, over **148.6 kJ per cubic metre of hot volume**. An additional absorbed heater counted in both the physical supply and the gain denominator remains subject to (1)–(2).

Alternatively take \(W=0,\ y\le0.001\) and allow a pressure deficit. Nonnegative \(O\), (1) and the gain condition give \(1.27O\le17589(b+y)/1.69+3562y-90\). Subtraction from the hot lower bound and conversion to SI imply **\(p_h-\bar p_o>78000\ {\rm Pa}\)**. On the stated radius graph every exterior point can be reached from the hot cut along a radial segment of length at most \(0.342\ell\). Thus any smooth scalar equilibrium carrying that contrast with \(|B|\le5.2\ {\rm T}\) must obey \(\ell\|J_\perp\|_\infty>43800\ {\rm A/m}\), by \(\nabla p=J\times B\). A harmonic guide has \(J=0\). These bounds test the predeclared 1.69 target, which charges the startup energy of one pulse. [Current and pressure equilibrium](fixed-field-thermal-profiles.md)

## An actual fuel-separated preparation

Choose the sufficiently weak N-220 wall with \(0.999\ell<r_{\rm wall}<1.001\ell\) and \(R/\ell\ge2^{45}\). Protect the cut \(r=a=0.6599\ell\), prepare the exact hot homogeneous population through \(r=0.6600\ell\), taper the tritium smoothly with \(n_T\le n_0\) up to \(0.6601\ell\), and set it to zero beyond. For example take pure nominal hot data in the plateau and a smooth convex interpolation to a fuel-free gas in the taper. The density and energy inside the remaining gas may be chosen subject to the measured accounts. Choose the finite dilation so the \(0.0001\ell\) homogeneous clearance exceeds \(ct\) for \(t\le1.5\) s. N-275's domain-of-dependence comparison gives the homogeneous solution on the hot cut throughout, for any regular physical continuation sharing the plateau data and fields. The two original interior magnetic marks remain inside this cut in the sufficiently weak branch. Circular torus volume is \(2\pi^2 Rr^2\). It follows that
\[
 \beta\ge\frac{0.999^2-0.6599^2}{0.6599^2}>1.29,\qquad
 y\le\frac{0.6601^2-0.6599^2}{0.6599^2}<0.00061 .
\]
Inserting these numbers in (1) gives the stricter **1.534** ceiling at matched pressure and \(W=0\). It holds for every positive operating duration up to 1.5 s, including when the transition burns and the exterior transports heat rapidly. Even an extra initial exterior tritium stock of 0.00039 per hot pair still gives the 1.582 ceiling. No material heat-transfer coefficient enters. [Original wall embedding](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md) · [Operating core, scale and cuts](shaped-wall-protected-pulse-performance.md)

## A wider hot core pays for its pressure-loaded exterior

There is a concrete modification in the opposite direction. Work in units of \(n_0e_kV_1\), where \(V_1=2\pi^2R\ell^2\). Protect \(r\le0.95\ell\), load the nominal hot population through \(0.96\ell\), interpolate to the pressure-loaded D/e population by \(0.98\ell\), and leave it through the actual wall. Its radius lies between \(0.99966\ell\) and \(1.00034\ell\) for the weak packet here. Smooth convex interpolation of the hot and buffer distributions preserves their common launch pressure \(p_*=60n_0e_k\) throughout. Take \(.01\ell>1.5c\,{\rm s}\) for the hot core, with both magnetic marks inside. Use the original nominal unit core collision rate and no extra local heat in its causal region. As in the narrow example, the energy conclusion applies to a regular evolution with these protected data. [Fuel-free buffer preparation](shaped-wall-synchronized-buffer.md) · [Finite-time domain of dependence](shaped-wall-causal-burn.md)

N-285's conservative lower bound \(b(1.5)>0.0121\) gives at least \(17500(0.0121)(0.95)^2=191.104375\) released units in just the protected hot volume. The actual nominal initial hot cost per pair is below 91.7 keV, from the electron and ion thermal defect bounds at 15 keV. Everywhere else the mass-shell inequality \(K\le p_{\rm mom}\cdot v\) gives \(U\le3p_*=180n_0e_k\) for any angular distribution at this initial raw pressure. Charging the entire vessel gives the following explicit upper costs.

| Initial population | Maximum billed units |
| --- | ---: |
| Hot plateau through \(0.96\ell\) | 84.51072 |
| Transition out to \(0.98\ell\) | 6.984 |
| All gas from \(0.98\ell\) to the shaped material | 7.250421 |

The gain on the no-auxiliary preparation therefore exceeds **1.935** at 1.5 s. With the same lower burn, up to **14.33** additional billed units of auxiliary energy, about **114.8 kJ per cubic metre of \(V_1\)**, still leaves gain above 1.69. Generally, if only a protected fraction \(f\) of the gas volume is priced at 91.7, the rest at 180, and this fraction produces at least 211.75 released units per unit volume, \(211.75 f>1.69[91.7 f+180(1-f)]\) suffices. This holds at \(f\ge0.843\). The original magnetic guide and the initially matched pressure work together at ignition. [Protected burn and full startup accounting](shaped-wall-protected-pulse-performance.md) · [Initial hot energy below 91.7 keV](shaped-wall-reactive-field-slew.md)

For the direct continuation of this controlled buffer all the way to a specular material wall, there is a definite negative result. A radial homogeneous kinetic distribution satisfies specular reflection on any shaped wall. The outer plateau has more than \(0.0196\ell\) clearance from the transition, enough for the same finite-speed comparison. Its D and electron counts are each \(1.505\times10^{22}\ {\rm m}^{-3}\) and it has no other pressure-carrying species. The two 100 eV edge limits then cap the summed scalar pressure at 482255.17 Pa. Yet the actual full-gate hot pressure exceeds 637000 Pa. The tracked endpoint needs at least one raw edge temperature above 132 eV. Thus **the wide-core preparation with this buffer at the material fails the full pulse**, even though its gain clears 1.935. This applies as well if one only assumes that the measured material gas has these counts and matches that pressure. A different material layer must also satisfy the wall flux, stability and equilibrium conditions on the same history. [Pressure tracking at these counts](shaped-wall-full-buffer-tracking.md) · [Kinetic restriction on the transition](shaped-wall-homogeneous-buffer-rigidity.md)

## Weak static fields also have a minimum distance from the guide

The energy budget also bounds the flat-volume mean of the exterior pressure on \(a<r<c=0.999\ell\), even if the material surface undulates outside this circular bore. Write \(h=1+r\cos\theta/R\) so the physical volume element is \(h\,r\,dr\,d\theta\,ds\). Nonnegative pressure and the annulus volume ratio greater than 1.29 give an exterior energy cost at least \((1-2^{-44})1.29 O_{\rm flat}\ge1.27 O_{\rm flat}\). Apply the preceding calculation to obtain \(p_h-\bar p_{\rm flat}>78000\) Pa for the same lean stock at target gain.

Use the N-274 compact stress test with \(X=f(r)e_r/h\), \(f=r/2\) on \(r<a\), \(f=a^2(c^2/r-r)/[2(c^2-a^2)]\) on \(a<r<c\), and zero elsewhere. Its divergence tests exactly \(V_h(p_h-\bar p_{\rm flat})\). The straight radial test has \(\|(\operatorname{div}X)I-2\operatorname{sym}\nabla X\|_{\rm op}\le c^2/(c^2-a^2)<1.78\). Dividing this bound by \(h\) and adding \(4\max|f|/(Rh^2)\) bounds the curved tensor by 1.8. Smooth compact approximations give the same inequality for integrable weak stress. Testing against the difference of the candidate and harmonic reference stresses and applying Cauchy–Schwarz yields
\[
 2\mu_0\frac{V_h}{V_c}(p_h-\bar p_{\rm flat})
 \le1.8\,d(2H_{\rm rms}+d),\qquad
 d=\left(V_c^{-1}\int_{r<c}|B-B_{\rm initial}|^2\right)^{1/2}.
\]
Use \(V_h/V_c>0.435,\ H_{\rm rms}\le5.2\ {\rm T}\) and \(\mu_0\ge1.25\times10^{-6}\) in SI. Then **\(d>4.5\ {\rm mT}\)**. This test allows internal current sheets with balanced traction and requires no material traction measurement. It costs a change in the actual equilibrium field on the bore. Maintaining the two target windings, stability and thermal budgets with that changed field is a separate existence question. [Weak-stress derivation and curved derivative](shaped-wall-pressure-energy-rigidity.md)
