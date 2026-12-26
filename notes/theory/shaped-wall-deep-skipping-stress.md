# A deeper normal-stress test for the four-box ion preparation

| Field | Value |
| --- | --- |
| ID | N-401 |
| Kind | Multi-depth kinetic stress obstruction and reaction-energy exclusion |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-256 accepted reaction, N-275 mixture, N-285 pulse contract, N-380 microscopic ceiling, N-394 wall-to-section transformation, N-398 curvature and momentum capacity, N-399 signed alpha recoil, N-400 four-box ion preparation |
| Requires | The N-400 uniformly maintained physical material trace, its finite-width cold populations, and the same sufficiently dilated shaped guide with 4.9–5.1 T at the material. The nominal pulse has zero electric field and total current, local neutrality, the occupation and 1.4 MPa scalar pressure bounds, unit matched BGK scattering, and conditional isotropic emission in the accepted reaction. |
| Produces | Exclusion of the four-box dynamical repair by a section within 0.90 μm of the material. Only cold D and T ions contribute to the lower interior stress estimate. |
| Status | The curved first-flight, weak momentum and birth-count reductions are manuscript arguments. Lean verifies the finite-width box, survival, stress, capacity and recoil estimates and rules out the actual N-285 finite-pulse contract under those identifications. |
| Last updated | 11 December 2026 |

**The N-400 four-box ion preparation fails the 1.5-second pulse.** It had removed the earlier stress surplus at depths near 1.7 nm. At another section, less than 0.90 μm from the material, ions on their first flight into the plasma alone supply **more than 0.134 Pa** of normal stress. The entire specified material trace supplies at most **0.0511 Pa**. On the current-free, electric-field-free guide, nuclear recoil would have to sustain an inward impulse exceeding **0.103 Pa s per unit wall area**. First impacts of the accompanying alphas would then carry **over 3.786 MJ/m²**, against a wall allowance of 900 J/m². [Four-box wall loading](shaped-wall-skipping-ion-trace.md) · [Earlier curved stress test](shaped-wall-curved-belt-momentum.md) · [Lean exclusion](../../PlasmaLean/Design/DeepSkippingStress.lean)

## Looking at a second depth

At each wall point take the inward normal \(e_x\), magnetic unit vector \(e_z\) tangent to the material and perpendicular tangent \(e_y\) oriented so a positive ion with \(u_y>0\) has increasing normal speed near the wall. Here \(u=p/m\), in m/s, and \(v=u/\gamma\). Each cold species has count \(n_s=2.2\times10^{22}\ {\rm m^{-3}}\) before mixing. The two signs of \(u_x\) and the two signs of \(u_y\) occur independently and with identical reflected densities. On D, \(13.9\le |u_x|\le14.1\); on T, \(11.3\le |u_x|\le11.5\). On both, \(260\le |u_y|\le266\) and \(|u_z|\le20\). The pressure-shell mixture leaves at least 0.999 of the full cold count throughout the pulse. N-400's 0.0511 Pa wall ceiling includes the smoothed electron population, the full finite ion boxes and all pressure shells. No upper bound on the arbitrary hidden gas-side normal stress is used apart from the total scalar pressure bound needed for geometry and storage. [Trace definition and wall stress](shaped-wall-skipping-ion-trace.md)

For the frozen tangent guide write \(d=e|B|x/r_0\), \(a=|u_x|_{\rm wall}\), \(b=u_{y,\rm wall}\) and \(\delta_s=r_0d/m_s\). Canonical tangential momentum and the perpendicular radius give, in the favorable \(b>0\) boxes,
\[
 |u_{x,\rm sec}|=\sqrt{a^2+2\delta_s b-\delta_s^2}.
\]
The Jacobian from wall to section momentum on either fixed transverse branch is \(a/|u_{x,\rm sec}|\). To obtain it, differentiate \(u_{y,\rm sec}=u_{y,\rm wall}-\delta_s\), \(u_{z,\rm sec}=u_{z,\rm wall}\) and the displayed square. Multiplication by the section stress weight \(m_su_{x,\rm sec}^2/\gamma_s\) therefore leaves \(m_s a|u_{x,\rm sec}|/\gamma_s\) in **wall** momentum coordinates. This formula preserves the full widths of the boxes.

Using \(4.34\times10^{-27}<r_0<4.35\times10^{-27}\ {\rm kg\,m/s}\), \(3.34\times10^{-27}<m_D<3.35\times10^{-27}\) kg and \(5.00\times10^{-27}<m_T<5.02\times10^{-27}\) kg gives the following margins. Every row uses \(b\ge260\) and the smaller normal momentum allowed for its entire box. The intervals for \(\delta_s\) have slack on both sides and hence cover a sufficiently thin open band about each indicated section.

| Dimensionless depth | \(\delta_D\) in m/s | Minimum D normal momentum per mass in m/s | \(\delta_T\) in m/s | Minimum T normal momentum per mass in m/s |
| ---: | ---: | ---: | ---: | ---: |
| 10 | 12.9–13.1 | 82 | 8.6–8.8 | 67 |
| 160 | 207–209 | 253 | 138–140 | 228 |

At \(d=10\), both section normal signs with the favorable tangential wall sign contribute. When backward-time continuation and survival are controlled on their entire return arcs, their normal stress after geometric transfer exceeds \(0.0831\) Pa. For the normalizations below the finite-width lower comparison is \(0.999^3(2.2\times10^{22})[(3.34\times10^{-27})13.9(82)+(5.00\times10^{-27})11.3(67)]/(2\cdot1.001)\). Even this section, about 53–56 nm deep, reverses the conclusion of the first thin-band comparison. The return arcs may pass deeper than the section before coming back; a pressure bound over a 4 μm normal tube suffices for their survival estimate since the cold ion gyroradii are below 1.8 μm. The nominal constant-pressure bulk meets that hypothesis.

At \(d=160\), use only **one quarter** of each species, with \(u_{x,\rm wall}>0\) directed into the gas and with \(b>0\). Because \(0\le\delta_s<260\le b\) at every prior depth of the marked branch, its squared normal speed is increasing all the way to the section. These ions reach the section before their first normal turning point and before any subsequent material hit. Their whole connecting segment lies between the material and the section in the frozen problem. At this depth the full-count frozen numerator with \(\gamma\) set to one is at least
\[
 \tfrac{2.2\times10^{22}}4
 \big[(3.34\times10^{-27})(13.9)(253)
     +(5.00\times10^{-27})(11.3)(228)\big]
 =0.135452779\ {\rm Pa}.
\]
All uncounted branches, electrons, helium and pressure shells are positive additions to the actual section stress. [Canonical crossing and Jacobian](shaped-wall-canonical-belt.md) · [Ion masses](https://physics.nist.gov/cuu/pdf/RevModPhys.97.025002.pdf#page=48)

## Survival in the reacting plasma and passage to the shaped member

A cold ion in these boxes has \(K<0.01\) keV everywhere along any unrefreshed magnetic flight, including the small phase neighborhood used for comparison. An accepted D–T pair must have invariant CM excess above 8 keV. Its **sum of lab parent kinetic energies** is at least that excess because the total lab pair energy is at least the invariant pair energy. Its partner therefore needs \(K>7.99\) keV. Pointwise \(\int K f\le \int p\cdot v f=3P\) for all charges together. Under \(P\le1.4\) MPa the count of such possible partners is below \(4.2\times10^6/[7.99(1.602176634\times10^{-16})]<3.3\times10^{21}\ {\rm m^{-3}}\). The entire accepted microscopic rate is at most \(1.8\times10^{-21}\ {\rm m^3/s}\); hence the nuclear removal frequency of a selected ion is below 6 s⁻¹. This estimate allows arbitrary compression or angular concentration within the pressure bound. The threshold on the partner is essential for bounding the loss by the small energetic population. [Bound over the microscopic response](shaped-wall-reacting-weak-wall-refill.md) · [Invariant accepted channel](shaped-wall-coupled-collisional-burn.md)

The whole triton gyroperiod at 4.9 T is less than 41 ns, using \(2\pi(1.001)m_T/(eB)\); deuterons are faster. On every reference branch under consideration the first backward material hit is strictly earlier than a full period. Aligned compact crossing subsets and sufficiently large finite dilation preserve this 41 ns bound. Under nominal unit BGK frequency plus the permitted nuclear loss the surviving fraction is at least \(\exp[-7(41\times10^{-9})]>0.999\). The proof uses this unscattered, unreacted positive component of the actual ion solution. Realization of the positive gains is unrestricted.

On the original curved wall define \(h(y)=160r_0/(e|B_W(y)|)\). Its maximum in the strength range is below \(0.887\,\mu{\rm m}\). Use a narrow band about this depth with upper edge below \(0.90\,\mu{\rm m}\). At a given parallel section, express the direction in the local normal and tangent guide frame from its wall footpoint. In the frozen guide the Jacobian calculation integrates a fixed smooth full-count reference ion law. Its favorable compact momentum boxes have a uniform positive normal velocity on the first connecting arc, and their endpoints are transverse. Alternatively first take a compact interior subset losing arbitrarily little of the reference integral. The range of wall strengths is compact; the normalized \(\delta_s\) varies only with dimensionless depth and mass. For smooth fixed reference densities their evaluations at the marked backward hits converge uniformly under the same local chart and field convergence as N-398. Continuous flight estimates on the compact transverse arcs transfer the section lower integrals uniformly in wall position and across a sufficiently thin band. This supplies a factor exceeding 0.999 on the frozen stress integral, including compact restriction and chart error. The monotone first branch stays within the local pressure-tested tube up to its material hit by the strict lower normal speed. The separate \(d=10\) two-branch calculation uses the same compact argument with its longer permitted inward excursion.

At all times after the first 41 ns, the physical wall trace at the true backward hit supplies at least 0.999 of the fixed cold law. Mild transport preserves at least 0.999 of this amount along the orbit; all other gains are nonnegative. The reference relativistic denominator is below 1.001 on these boxes. The deep lower stress is therefore at least \(0.999^3(0.135452779)/1.001>0.134\) Pa, almost everywhere across the band. Weak boundary traces suffice on these transverse branches by the characteristic flux measure. No initial continuation of the boxes throughout the gas is needed. [Curved characteristic comparison](shaped-wall-curved-belt-momentum.md)

## Time-integrated momentum and the cost of recoil

Use \(X=\chi\nabla x\) from N-398, with \(x\) the inward physical signed distance and the monotone cutoff dropping across the deeper band at \(h(y)\). Uniform dilation gives \(0.999\le J\le1.001\) for the normal volume Jacobian. Writing \(\kappa=\|\nabla^2x\|_{\rm op}\) and \(\beta=\|\nabla(h\circ\pi)\|\), arrange
\[
 1.001(4.2\times10^6)[(0.90\times10^{-6})\kappa+\beta]<0.0002\ {\rm Pa}.
\]
These choices and both ion-flight comparisons hold simultaneously at a sufficiently large finite dilation. The section then extracts more normal momentum per unit area and time than is supplied through the wall, by at least
\[
 0.999(0.134)-0.0511-0.0002>0.082\ {\rm Pa}.
\]
Local neutrality, the electron spin occupation bound, the D/T/e/fully stripped helium composition and \(P\le1.4\) MPa give \(|g|<11000\ {\rm kg/(m^2s)}\) for the total charged momentum density. The entire signed momentum change available to this test is at most \(2(11000)(1.001)(0.90\times10^{-6})<0.01982\ {\rm Pa\,s}\). With zero projected force the surplus can therefore persist for less than 0.242 s beyond the first 41 ns. On the full gate, stop the momentum test one picosecond early. The required source impulse per unit material area exceeds
\[
 0.082(1.5-41\times10^{-9}-10^{-12})-0.01982>0.103\ {\rm Pa\,s}.
\]
[Weak normal momentum and geometry](shaped-wall-curved-belt-momentum.md) · [Momentum storage estimate](shaped-wall-canonical-belt.md)

For the prescribed field \(E=0,\ j=0\) and locally total-momentum-conserving scattering, D–T recoil is the sole charged body force. N-399 selects births whose incident total momentum has positive projection on the material's outward normal at that birth. Each such birth supplies at most \(6.7\times10^{-21}\ {\rm kg\,m/s}\) of signed inward charged impulse in conditional expectation. Use the wider alpha emission cap \(\omega\cdot n\ge0.1\), of probability 0.45 and conditional mean direction \(0.55n\). Its mean lab kinetic energy for each retained parent pair is at least \(K_\alpha^*>3.42\) MeV. Every retained direction has outward lab momentum at least \(0.1(160)-0.00012(165)\ {\rm MeV}/c\). The last picosecond is enough for its first material hit from this deeper collar. Indeed the initial normal speed exceeds \(1.27\times10^6\ {\rm m/s}\). Enforce the same local signed-distance and field bounds of N-399 within a fixed millimetre tube by uniform geometric dilation. The resulting \(|\ddot{x}|<1.7\times10^{17}\ {\rm m/s^2}\) leaves more than \(1.1\times10^6\ {\rm m/s}\) of outward speed over \(10^{-12}\) s. Its displacement exceeds the full \(0.90\,\mu{\rm m}\) depth before this horizon. Each marked alpha survives to first impact with weight above 0.999 at unit relaxation. [Signed recoil, Lorentz boost and first-hit energy](shaped-wall-alpha-recoil-incidence.md)

The source count, integrated over all marked births and normalized by the material area, is at least \(0.103/(6.7\times10^{-21})\). The actual gross area-mean incidence integrated over the pulse is consequently greater than
\[
 \frac{0.103}{6.7\times10^{-21}}(0.999)(0.45)(3.42)(1.602176634\times10^{-13})
 >3{,}786{,}000\ {\rm J/m^2}.
\]
The N-285 performance contract permits an integral of peak material flux at most 900 J/m². Conversely, adhering to this heat allowance requires other forces to supply an inward impulse exceeding \(0.10297\ {\rm Pa\,s}\) to the same tested collar. This exclusion uses the four physical ion boxes at the stated counts as maintained material traces. Changing the trace, adding a projected electromagnetic force, or changing the ion survival on the measured paths changes the test. It leaves the N-400 calculation at its original depth valid. [Finite-pulse deduction](../../PlasmaLean/Design/DeepSkippingStress.lean)
