# The controlled buffer cannot feed a transparent thin wall layer

| Field | Value |
| --- | --- |
| ID | N-407 |
| Kind | Moving kinetic interface condition, energy-resolved mismatch and quantitative transport through a finite wall layer |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-225 ordinary kinetic transmission, N-275 accepted reaction and characteristic laws, N-285 wall contract, N-293 angular wall cost, N-362 shaped characteristics, N-386 fuel-free preparation, N-404 full-gate control, N-405 stationary canonical slab |
| Requires | The original N-386 high radial D/e shell and its N-404 time-dependent controlled physical trace at the buffer edge. The sharp test uses ordinary traces and no interface sources or impulsive force. The layer test uses the stated field, curvature, coverage and attenuation bounds and the actual gross first-hit wall readout. |
| Produces | A lower bound on the unsigned phase-space source needed by a sharp join, and a direct exclusion of a finite class of arbitrarily profiled transitions from the same buffer to the measured material |
| Status | The moving-interface and first-impact reductions are manuscript proofs. Lean verifies transversality cancellation, angular and kinematic inequalities, curved crossing and area-weighted energy budgets, and failure of the N-285 pulse contract. |
| Last updated | 11 December 2026 |

**The N-404 controlled radial buffer and N-405 canonical slab cannot share a transparent interface, even while their scalar pressures agree.** A direct join generates more than \(6\times10^{11}\ {\rm W/m^2}\) in energy-weighted *unsigned* kinetic surface exchange. For a separate test, replace the jump by an arbitrary transition all the way to the shaped material. At the minimum N-386 shell momentum, a regular fully covering layer up to **350 m** thick under the field and curvature bounds below transmits more than **\(4.33\times10^{11}\ {\rm J/m^2}\)** of available first-hit energy over the nominal gate before accounting for attenuation. The permitted energy-weighted mean survival is below **\(2.1\times10^{-9}\)**. Unit-rate relaxation excludes that entire class of transitions. [Controlled buffer](shaped-wall-full-buffer-tracking.md) · [Stationary canonical slab](shaped-wall-canonical-harmonic.md) · [Lean pulse exclusion](../../PlasmaLean/Design/BufferTransmission.lean)

## The surviving radial cohort

Write \(h(t)\) for the requested actual nominal core pressure, \(p_*=480652.9902\) Pa and \(P\) for the N-386 buffer's fixed matched thermal pressure. Through 1.5 s we have \(h(t)<955137\) Pa and \(959000<P\le2p_*\). The positive component of the buffer which has never been refreshed since launch carries the weight
\[
 e^{-\Lambda(t)}=\frac{P-h(t)}{P-p_*}>0.008 .
\]
Its isotropic launch shell carried more than 480652 Pa, so its surviving tagged shell alone supplies over \(p_{\rm tag}=3845\) Pa throughout the gate. The two species together supply this bound. It makes no assumption about the shares carried by D and by electrons. With \(r=|p|\), the support has \(M<r<2M\) and \(M\ge1000m_Tc\). Throughout this shell \(K/r\ge0.999c\) and \(|v|\ge0.999c\). For example \(K/(rc)=\sqrt{1+(mc/r)^2}-mc/r\ge1-mc/r\). The distribution is exactly radial and its signed particle and energy fluxes vanish. Its finite outward and inward fluxes must still be matched separately by the exterior transport. [Launch, target and exact Duhamel solution](shaped-wall-synchronized-buffer.md) · [Full-gate headroom](shaped-wall-full-buffer-tracking.md)

## A moving interface requires velocity-resolved transmission

Let a smooth spacetime interface have unit normal \(n\) from the buffer to the outer preparation and signed laboratory normal speed \(u\). Write \(f_s^-,f_s^+\) for ordinary one-sided traces in physical phase coordinates. Integrating the weak transport equation across a pillbox gives the surface measure
\[
 (v_s(p)\cdot n-u)(f_s^+-f_s^-)\,d^3p\,dA\,dt .
\]
The terms due to a locally bounded force and ordinary volume sources have no singular interface measure in this calculation; the momentum divergence differentiates no spatial jump distribution. Under transparent transmission this measure must vanish **as a distribution in momentum for each species**. At fixed tangential momentum the massive relativistic normal velocity is strictly increasing in normal momentum, with positive derivative. The level \(v_s\cdot n=u\) has momentum volume zero, including when the interface is moving. Thus the two ordinary traces agree almost everywhere. In particular any fixed interface with a time-independent shell trace is incompatible with the increasing pressure of the exact N-404 buffer. The explicit N-405 slab has a further count mismatch at any spatial location, since its triton count is positive and the buffer has none. [Earlier fixed-interface transmission law](../reasoning/2026-12-10-shaped-wall-equilibrium/kinetic-interface.md) · [Ordinary and singular surface populations](shaped-wall-kinetic-surface-stress.md)

There is also a quantitative statement involving only the buffer's tagged D/e energy and the canonical slab's angular support. In N-405's pressure-loaded finite preparation, choose its energetic field-parallel shells as specified with pitch sine at most \(0.1\). Its separate compact cold D/e populations and harmonic correction are far below \(M\). Then at \(r\ge M\) the outer preparation vanishes off the two field-parallel cones. The tagged inner population is isotropic at these radii, also when the two endpoints have equal scalar pressure. Write \(\omega=p/r\) and keep \(|\omega\cdot n|\ge0.8\) outside the two field cones. This is an antipodally symmetric direction set. The mean of \(|\omega\cdot n|\) on the two normal caps, integrating against the full-sphere probability measure, is \(0.18\). The excluded field cones together occupy fraction \(1-\sqrt{1-0.1^2}<0.0051\). Irrespective of the relative direction of \(n\) and \(B\), the surviving integral is therefore at least \(0.18-0.0051\). Pairing opposite velocities gives
\[
 |v\cdot n-u|+|-v\cdot n-u|\ \ge\ 2|v\cdot n|.
\]
On the retained directions \(f^+=0\); positivity of the incoming-side mixture gives \(|f^+-f^-|\ge f_{\rm tag}\). Since its raw scalar pressure is the integral against \(r|v|/3\), the species-summed energy-weighted absolute source density per unit laboratory area and time satisfies
\[
 \sum_{s=D,e}\int K_s|v_s\cdot n-u|\,|f_s^+-f_s^-|\,d^3p
 \ \ge\ 3(0.18-0.0051)(0.999c)(3845)>6\times10^{11}\ {\rm W/m^2}.
\]
This remains a test at an instant when the two selected spectra agree in total pressure, and allows arbitrary interface motion. A cancelling signed energy flux across the join cannot remove this velocity-resolved residual. The displayed integral measures total variation of a hypothetical surface source weighted by particle kinetic energy. A real material surface with a reflection or conversion law would require its own balance. [Compact cold support and high-shell directions](shaped-wall-canonical-harmonic.md) · [Shell-wise angular wall cost](shaped-wall-angular-budget.md)

## A finite transition to the measured material

Let \(d(x)\) denote inward distance from the material \(W\) and assume an embedded regular interior normal tube to depth \(L\). Prescribe the actual N-404 **outgoing particle trace** on the parallel interface \(d=L\) for the departure times under consideration. Allow unrestricted shell-side populations and ordinary positive gains. Assume \(E=0\), \(|B|\le B_{\max}\) and \(\|\nabla^2d\|_{\rm op}\le\kappa\) on the connecting tube. Fix \(a\in(0,1)\) and tag the high-shell departures with \(-\omega\cdot\nabla d\ge a\). The integrated outgoing energy flux per unit **inner-surface** area from this cone is at least
\[
 Q_{\rm out}=\frac34(1-a^2)(0.999c)\,p_{\rm tag},
\]
because the normalized cosine integral on that hemisphere cap is \((1-a^2)/4\). For \(a=0.8\), it exceeds \(3.109\times10^{11}\ {\rm W/m^2}\).

Before first impact, the tagged particle's radius and speed are constant in magnetic flight. The rotation of its unit momentum is bounded by \(e cB_{\max}/M\), and the change of the signed-distance normal along the orbit is bounded by \(c\kappa\). Set \(\Omega=e cB_{\max}/M+c\kappa\), which has units of inverse seconds. Until a return or impact we have
\[
 -\omega(s)\cdot\nabla d(x(s))\ge a-\Omega s,\qquad
 L-d(x(s))\ge v_{\min}(as-\Omega s^2/2)
\]
as long as \(a-\Omega s>0\). The sign prevents re-crossing the launch surface before the wall. In consequence, the scale-dependent flight test
\[
 \Omega\tau<a,\qquad L<v_{\min}(a\tau-\Omega\tau^2/2),\qquad v_{\min}=0.999c
 \tag{1}
\]
forces a strictly transverse first hit by time \(\tau\) for the whole cone. This argument needs only the local tube in which the still-monotone paths lie. The magnetic-field direction can change and the surface can be nonaxisymmetric.

For the actual weak N-220 shaped family at sufficiently large finite dilation, a normal tube of any chosen fixed width is regular and the curvatures tend uniformly to zero. Use \(\kappa\le10^{-4}\ {\rm m}^{-1}, B_{\max}\le5.2\) T. With \(M\ge1000m_Tc\), \(m_T>5.00\times10^{-27}\ {\rm kg}\), (1) holds for \(L\le350\) m, \(a=0.8,\ \tau=2\,\mu{\rm s}\). In fact \(\Omega<2\times10^5\ {\rm s}^{-1}\), so the minimum outward projection exceeds \(0.39\) and the displacement bound exceeds 350 m. A larger allowed \(M\) and smaller curvature allow (1) to test larger distances. The flight time must leave time for measured arrivals within the finite gate; no energetic particle covers more than \(c\tau\). The 350 m value uses the minimum shell cutoff. It does not express an optimal layer thickness. [Normal coordinates and dilation on the shaped family](shaped-wall-curved-belt-momentum.md) · [Relativistic SI constants](https://physics.nist.gov/cuu/pdf/JPCRD2022CODATA.pdf)

The two species have charge magnitudes \(e\). Unrefreshed electrons have no fusion sink; the unrefreshed D parent is outside the 200 keV incident acceptance by its preserved radius. At unit relaxation the positive unscattered remainder reaching the wall has weight \(e^{-\tau_{\rm hit}}>0.999\). More generally let \(\bar s\) be its survival averaged over the tagged departures, with weights given by their nonnegative **departing energy flux**, including the true launch area, time and momentum. Positive additional transport and collision gains can only increase gross incidence. The conservative characteristic crossing map carries \(|v\cdot n_{\rm in}|\,dA_{\rm in}\,dt\,d^3p\) to \(|v\cdot n_W|\,dA_W\,dt_{\rm hit}\,d^3p_{\rm hit}\). Strictly monotone distance ensures that each counted first arrival has a unique last tagged departure on this segment. This compares actual gross energy arriving at the material; repeated reflections and the opposite direction are unnecessary. [Physical first-impact counting](shaped-wall-emitted-wall-returns.md) · [Shaped characteristic trace](shaped-wall-characteristic-aperture.md)

Normalize by the **full material area** \(A_W\). The normal-offset Jacobian \(dA_{\rm in}/dA_W=(1-L\kappa_1)(1-L\kappa_2)\) exceeds \(0.93\) here. If the covered emitting surface consists of a subset of normal footpoints of material area \(\eta A_W\), with these same flight hypotheses all the way to the material, the comparison acquires the factor \(\eta\). The landing points need not have the same footpoints as their departures. For full coverage, all departures up to \(1.5-\tau\) arrive by gate closure, hence
\[
 \frac{\text{tagged energy sent}}{A_W}
 \ \ge 0.93(1.5-2\times10^{-6}) Q_{\rm out}>4.33\times10^{11}\ {\rm J/m^2},\qquad
 \frac{\text{energy actually arriving}}{A_W}
 \ \ge \bar s\,\frac{\text{tagged energy sent}}{A_W}.
\]
The operating allowance on the integral of the peak surface heat flux is only \(600(1.5)=900\ {\rm J/m^2}\). Thus \(\bar s<2.1\times10^{-9}\) is required under full coverage. For a partial cover the necessary inequality is \(\eta\bar s<2.1\times10^{-9}\), with the mean evaluated on its actual emitting part. At nominal unit rate, an independent prefix already gives over \(577000\eta\ {\rm J/m^2}\) by \(4\,\mu{\rm s}\) from the first \(2\,\mu{\rm s}\) of departures, against the full-coverage pulse allowance of \(0.0024\ {\rm J/m^2}\) on that prefix. A buried buffer with a distant material wall, strongly attenuating intermediate transport, a thicker layer beyond (1), a different initial radial shell or an electric field changing the tagged trajectories requires a new comparison. This result concerns the actual trace at the start of the transition. The protected homogeneous solution on an interior subset alone does not supply that trace. [Operating-point definition](shaped-wall-protected-pulse-performance.md) · [Finite-gate Lean deduction](../../PlasmaLean/Design/BufferTransmission.lean)
