# The pressure and wall spectrum required by a thin thermal layer

| Field | Value |
| --- | --- |
| ID | N-342 |
| Kind | Stationary kinetic lower bounds and a control-volume test for finite pulses |
| Addresses | G-1, G-2, G-7, G-8, Q-39 |
| Depends on | N-290, N-296, N-325, N-330, N-332, N-333, N-336, N-337 |
| Dependency requirement | Finite measured moments of the physical charged-particle distributions. The stationary estimate uses a planar collisionless, zero-electric-field layer with tangent magnetic field and a specular wall for the incident-spectrum calculation. |
| Produces | A width bound even for a trace-balanced anisotropic layer, a high-energy wall test for gyrotropic carriers, and explicit additional terms for a curved time-dependent pulse |
| Status | Manuscript moment reductions, incident-spectrum estimates and box integration. Lean checks the two-ended integral inequality, positivity estimate, sub-GeV rigidity bounds and physical thresholds. |
| Last updated | 11 December 2026 |

An arbitrary collisionless current distribution cannot connect the nominal hot-core moments to a low-incidence material wall in a stationary planar scalar equilibrium across a width of **1.1 mm or less**, under the measured end-moment and field assumptions below. This permits unequal transverse kinetic pressures and arbitrary rotation of the tangent field. If the kinetic stress is gyrotropic throughout, the low-power wall faces a stronger requirement at *any* layer width. More than 32 Pa (T m)² of its fourth normal moment must come from particles above **2 TeV** when the hot endpoint has the stated moment and vanishing mixed moment. This is a constraint on an energy-weighted tail. Small density or low pressure temperature alone does not bound it.

## The stationary calculation

Use a fixed Cartesian normal \(x\), transverse coordinates \(t=(y,z)\), and \(h=(B_z,-B_y)\). For each massive charged species \(s\) put \(D_s=\gamma_s m_s\), \(v=p/D_s\), and use physical density relative to \(d^3p\). N-296 derived the following exact moment equations for arbitrary steady distributions, including separately populated trapped branches:
\[
 U=\sum_s\int\frac{p_x^4}{3q_s^2D_s} f_s,\quad
 G=\sum_s\int\frac{p_x^2p_t}{q_sD_s}f_s,\quad
 U'=h\cdot G,\qquad G'=(P_{tt}-P_{xx}I)h.
\]
Here \(P_{ij}=\sum_s\int p_i v_j f_s\) is the actual laboratory momentum flux. The proof tests the full particle equation with \(p_x^3/(3q_s^2)\) and \(p_xp_i/q_s\). The charge signs in \(G\) matter. Along magnetic arclength \(s=\int |h|\,dx\), a bound \(\xi\ge\|(P_{tt}-P_{xx}I)\hat h\|\) controls the slope of \(G\). For total magnetic arclength \(S\) use the left bound up to \(S/2\) and the right bound after it. This gives
\[
 |U_R-U_L|\le \frac{S}{2}(|G_L|+|G_R|)+\frac{\xi S^2}{4}.
\]
The result holds by integration in \(x\) even where \(B\) vanishes. If \(P\) is gyrotropic about a tangent \(B\), the transverse difference is proportional to \(B_t B_t^T\); it annihilates \(h\). With \(G_L=0\), both \(G\) and \(U'\) vanish. [Original fourth-moment and gyrotropy identities](shaped-wall-gyrotropic-pressure-support.md)

The scalar C4 test on this very field is \(p_{\rm tr}+|B|^2/(2\mu_0)=\mathrm{constant}\). The kinetic normal balance is \(P_{xx}+|B|^2/(2\mu_0)=C\), from the normal momentum equation and static Maxwell–Ampère with \(E=0\). If \(p_{\rm tr}=P_{xx}\) at one point, scalar balance requires equality everywhere. This still permits a nonzero matrix \(P_{tt}-P_{xx}I\). Its eigenvalues are opposite, and positivity of \(P_{tt}\) bounds their magnitude by \(P_{xx}\le C\). Also \(|B|^2\le2\mu_0 C\). These are simultaneous bounds on the whole interior, independent of any prescribed current profile or monotonicity of field strength. The scalar argument applies to a non-Maxwellian hot launch if its stated moments are measured. [Trace and normal pressure of a planar front](shaped-wall-thermal-scalar-stress.md)

## Measuring the two end moments

For an isotropic Jüttner gas at temperature \(\Theta\) in joules, \(G=0\) by parity and the exact expression is
\[
 U=\sum_s n_s(\Theta_s/q_s)^2[m_s+(\langle K_s\rangle+\Theta_s)/c^2].
\]
At \(5\times10^{19}\) m\(^{-3}\) each of D and T and 15 keV, the two rest-mass terms alone exceed **93 Pa (T m)²**. The combined hot pressure for D/T/e is 480652.9902 Pa. A 5 T end field with \(\mu_0\ge1.256\times10^{-6}\) gives \(C<1.05\times10^7\) Pa. With \(\mu_0\le1.257\times10^{-6}\) this gives \(|B|<5.14\) T everywhere. Only the numerical moment inequalities and the equality \(p_{\rm tr}=P_{xx}\) at the hot end are needed in the width proof. The entire pointwise Jüttner spectrum at a finite cut is a stronger input than these measurements. [Nominal hot pulse](shaped-wall-protected-pulse-performance.md) · [Relativistic thermal moment derivation](shaped-wall-gyrotropic-pressure-support.md)

At a specular wall let \(dQ_s=K_s|p_x| f_s\,d^3p/D_s\) denote the one-way incident kinetic power measure, on momenta directed into the wall only. Compare the two directions by reflection, then use \(|p_t p_x|\le|p|^2/2\), \(|p_x|^3\le|p|^3\) and \(|p|^2/K=2m_s+K/c^2\). For any energy band,
\[
 |G_{\rm band}|\le\sum_s\int_{\rm band}\frac{2m_s+K/c^2}{|q_s|}\,dQ_s,\qquad
 U_{\rm band}\le\frac23\sum_s\int_{\rm band}
 \frac{|p|}{|q_s|}\frac{2m_s+K/c^2}{|q_s|}\,dQ_s.
\]
Per-particle factors vanish or have finite limits at zero kinetic energy. The weight is local power per wetted area. A total device energy in joules or the power actually deposited after reflection would give a different observable. [Wall spectrum and one-way power](shaped-wall-fermion-wall-pressure.md)

For singly charged D/T/e with rest energy at most \(2.82\times10^9\) eV, \(K\le1\) GeV implies rigidity below 9 T m and \((2m+K/c^2)/|q|<7.45\times10^{-8}\) kg/C. Thus a **600 W/m²** cap gives \(U_{\le1\,{\rm GeV}}<0.00027\) Pa (T m)² and \(|G_{\le1\,{\rm GeV}}|<4.5\times10^{-5}\) Pa T m. For \(K\le2\) TeV the corresponding upper factors are 6710 T m and \(2.25\times10^{-5}\) kg/C, from \(R^2c^2=(K/e)(K/e+2mc^2/e)\) and \(c\ge2.99\times10^8\) m/s. This gives \(U_{\le2\,{\rm TeV}}<61\) Pa (T m)². Hence if gyrotropy forces transfer of the whole \(U>93\) to the wall, **\(U_{>2\,{\rm TeV}}>32\)**. This claim includes full untruncated spectra: all particles in the high-energy tail enter its right-hand reading.

For the width test, suppose the **whole** wall measurements give \(|G_R|\le4.5\times10^{-5}\) and \(U_L-U_R>90\) in these units, and the hot end gives \(G_L=0\). Sub-GeV spectra under the gross cap suffice. An unbounded spectrum can instead be checked by its measured high-energy moments plus the two band inequalities. A layer of physical width \(d\) has \(S\le5.14d\). At \(d\le0.0011\) m the two-ended bound with \(\xi=C\le1.05\times10^7\) Pa yields \(U_L-U_R<84\), a contradiction. The conclusion applies even to an anisotropic transverse tensor consistent with the measured scalar pressure. It leaves the 19 mm window of the reference stability problem open. Low temperature alone would give no high-energy certification: an outgoing narrow beam and its specular reflection at momentum magnitude \(p\gg mc\), normal to the wall, can hold a fixed fourth moment with number density proportional to \(p^{-3}\). Their pressure and incidence both tend to zero. [Stable-clearance hypotheses](shaped-wall-uniform-tilted-collar.md) · [Compiled bounds](../../PlasmaLean/Design/ThermalMomentWidth.lean)

## A finite-duration test in three dimensions

Fix a Cartesian ray or box in a curved plasma. Write \(n\) for the fixed normal, \(p_t\) for the two transverse components, and \(a_s=p_n^3/(3q_s^2)\), \(b_s=p_np_t/q_s\). For a possibly reacting Vlasov solution with source \(C_s\), the same multipliers give the exact ray equations
\[
 \partial_n U=h\cdot G+r_U,\qquad
 \partial_n G=(P_{tt}-P_{nn}I)h+r_G.
\]
Here \(r_U\) consists of \(-\partial_t\sum_s\int a_s f_s\), minus the tangential divergence of \(\sum_s\int a_s v_t f_s\), the source moment \(\sum_s\int a_s C_s\), and \(E_n\sum_s\int p_n^2 f_s/q_s\). For \(r_G\) use \(b_s\) for the temporal, tangential-flux and source terms. Its electric contribution is \(\sum_s\int(E_n p_t+p_n E_t)f_s\), and the normal magnetic component contributes \(B_n(P_{zn},-P_{yn})\) in an oriented frame \(n,y,z\). With \(B_n=0\) this last term vanishes. These equations use the physical Cartesian tensor in the box, so curvature enters through the measured fields and fluxes.

For any fixed time, integrating the errors gives
\[
 |\Delta U|\le \int |r_U|\,dx
  +\frac S2\left(|G_L|+|G_R|+\int |r_G|\,dx\right)
  +\frac{\xi S^2}{4}.
\]
To obtain the \(r_G\) factor apply the bound from the nearest magnetic-arclength end on each half of the ray. Each half has magnetic length \(S/2\). The two one-sided integrals of \(|r_G|\) are disjoint apart from the splitting cut. This prices deviations from planar stationarity at any chosen time without assuming they are small. For space-time averaging, temporal derivatives give endpoint changes of the actual moment storage, and integrated transverse divergences give side fluxes. If \(h\) varies in the averaging variables, include the covariances of \(h\) with \(G\) and \(P_{tt}-P_{nn}I\) before applying a bound to the mean equations. No such three-dimensional small-error measurement follows from the nominal 1.1 mm estimate. For the specified reacting curved history the independent thermal-traction prism already gives a direct finite-duration exclusion. [Curved pulse and its time-integrated momentum test](shaped-wall-evolving-thermal-pedestal.md)
