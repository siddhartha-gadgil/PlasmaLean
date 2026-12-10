# The first loss of static force balance when the pressure-matched core ignites

| Field | Value |
|---|---|
| ID | N-280 |
| Kind | First-order force obstruction, necessary electric drive and volume-pressure test |
| Addresses | G-1, G-2, G-4, G-7, G-8, Q-39 |
| Depends on | N-220 for the nonaxisymmetric Neumann guide, N-258 for the certified reaction and alpha moments, N-261 for the separate radiation sensitivity, N-275 for the local kinetic source, N-279 for the actual isobaric launch |
| Dependency requirement | A regular right-hand evolution of the specified charged spectra and fields, with enough spatial differentiability to commute Faraday's law and curl for the magnetic-force tangent. The original pulse has a specular conducting rigid wall, no radiation and common BGK frequency \(1\,\mathrm{s}^{-1}\). |
| Status | Analytic wall transversality, kinetic source evaluation and weak virial reductions below. Lean proves the Faraday and field-tangency derivatives, radial mean-value obstruction conditional on transversality, line-integral bound, eventual residual and SI inequalities. |
| Last updated | 10 December 2026 |

At the pressure-matched launch the hot core pressure starts increasing by **more than 140,750 Pa/s**, while the cold pressure starts with zero slope. Along any original radial path across the \(0.05\ell\) transition, the signed static force residual consequently exceeds **\(140{,}000\,t\) Pa for all sufficiently small positive times \(t\)** in seconds. A second argument rules out repairing this launch by changing its initial electric field. The radial pressure source varies along a field line of the actual guide somewhere in the transition, whereas the magnetic-force tangent is perpendicular to the guide for every electric drive. This is an obstruction to successive **static scalar-MHD snapshots**. The kinetic evolution can carry the required inertia or non-scalar stress. [N-279 launch and finite gate](shaped-wall-isobaric-causal-burn.md) · [Lean theorems](../../PlasmaLean/Design/IgnitionForceBalance.lean)

## What starts increasing, and by how much

The hot endpoint has \(n_D=n_T=n_0=5\times10^{19}\,\mathrm m^{-3}\), \(n_e=2n_0\), with all three centered Maxwell–Jüttner distributions at 15 keV. The cold endpoint has only deuterons and electrons, each at \(300n_0\) and 0.1 keV. A convex mixture with weight \(w(d/\ell)\) interpolates between them. Here \(d\) is Euclidean distance to the central circle, \(w=1\) through \(d=0.70\ell\) and \(w=0\) from \(d=0.75\ell\). The scalar pressure is initially \(480652.9902\) Pa everywhere. Set \(q_s=\boldsymbol p\cdot\boldsymbol v_s/2\) and \(K_s\) equal to kinetic energy in keV. The scalar pressure is \(2/3\) of the summed \(q_s\) moment. At these centered isotropic launches the derivative of the scalar thermal pressure agrees with the derivative of the uncentered trace. Subtracting the bulk momentum flux contributes zero to first order at rest. The absent alpha species has isotropic first-order gain and zero first-order momentum density.

Spatial streaming contributes zero to this scalar derivative because the launch spectra and their spatial derivatives are radial in momentum and the streaming factor is odd. Magnetic rotation annihilates each radial spectrum. An arbitrary launch electric field also contributes zero: integration by parts pairs the radial spectrum with the odd momentum gradient of \(q_s\). It may create a first-order vector momentum. The remaining scalar source \(S(d)=\partial_t p(0,x)\) depends only on the local weight \(w(d/\ell)\). This uses the local reaction and collision laws and the launch spectra, with no assumption that the transition stays isotropic later. The kinetic regularity stipulated in N-275 justifies moving these derivatives under the moment integrals. [Local sources and regularity, N-275](shaped-wall-causal-burn.md)

At the pure hot endpoint the common BGK target is exactly the initial state, including the absent alpha population. Write \(b\) for events per initial hot pair. At \(b=0\) the clipped two-temperature rate certificate gives \(b'(0)\ge 0.005(1.749)=0.008745\,\mathrm s^{-1}\). Conditional isotropic CM emission gives \(\mathbb E K_\alpha>3420\) keV per selected event. Every direction satisfies \(K_\alpha<6700\) keV and \(m_\alpha c^2>3727000\) keV, hence

\[
 0\le K_\alpha-q_\alpha=\frac{K_\alpha^2}{2(K_\alpha+m_\alpha c^2)}<6.1\ {\rm keV}.
\]

The two removed parent \(q\) moments cost at most \(400\) keV together because \(q_s\le K_s\le|\boldsymbol p|^2/(2m_s)\) and each accepted incident momentum energy is below 200 keV. The conditional lower bound on the alpha average survives weighting by the incoming rate. With \(j=1.602176634\times10^{-16}\) J/keV this gives

\[
 S_{\rm hot}>\tfrac23 n_0j(0.008745)(3420-6.1-400)
   >140750\ \mathrm{Pa/s}.
\]

At the pure nonradiating cold endpoint \(b'=0\) because there is no tritium; its BGK target also equals its initial state, so \(S_{\rm cold}=0\). This argument uses the actual selected D–T channel and zero **conditional** CM dipole. A directionwise alpha bound alone gives a smaller number. [N-258 kinetic and two-body bounds](shaped-wall-coupled-collisional-burn.md) · [Exact positive quadrature for the clipped response](../reasoning/2026-12-10-shaped-wall-equilibrium/computations/coupled_collisional_burn.py)

## The local force tangent and the path test

Write \(B(0)=H\), \(E(0)=E_0\), \(\operatorname{curl}H=0\), and let \(F_B=\mu_0^{-1}(\operatorname{curl} B)\times B\) be the magnetic force density used in static MHD. For a regular solution of Faraday's law, differentiable from the right into \(C^1\) spatially with \(E_0\) twice spatially differentiable, the actual derivatives are

\[
 \dot B_0=-\operatorname{curl}E_0,\qquad
 \partial_t\operatorname{curl} B|_0=-\operatorname{curl}\operatorname{curl}E_0,\qquad
 \dot F_B|_0=-\mu_0^{-1}(\operatorname{curl}\operatorname{curl}E_0)\times H .
\]

The second product-rule term vanishes by the vacuum curl. Alternatively, time differentiability on each compact set in the weak spatial topology suffices for the corresponding smooth weak tests when products are justified. A pointwise bound on \(E_0\) alone supplies no bound on its second curl.

Take a fixed piecewise smooth curve \(\Gamma\), oriented from the cold endpoint to the hot endpoint. Define \(L(t)=\int_\Gamma F_B(t)\cdot dx\) and \(D(t)=p(t,x_h)-p(t,x_c)-L(t)\), in pascals. These equalities use the actual kinetic pressure. The fundamental theorem along the path identifies \(D(t)=\int_\Gamma(\nabla p-F_B)\cdot dx\) when the pressure is spatially differentiable. Uniform right differentiability on this compact path permits differentiation under the integral. At the original \(E_0=0\), \(D(0)=0,\ D'(0)=S_{\rm hot}>140750\) Pa/s. The right slope gives \(D(t)>140000t\) Pa for every sufficiently small \(t>0\). On a straight physical radial segment of length \(0.05\ell\), the supremum of the force-density residual consequently exceeds \(2.8\times10^6 t/\ell\) Pa/m when \(\ell\) is in metres. This quotient bounds a gradient or force somewhere; \(S_{\rm hot}\) itself is a pressure rate, spatially constant throughout the initial hot plateau.

For a proposed smooth drive to yield balanced snapshots through a positive sequence of times approaching launch, \(D'(0)\) must be zero. Hence

\[
 \mu_0|S_{\rm hot}-S_{\rm cold}|
  \le \int_\Gamma |H|\,|\operatorname{curl}\operatorname{curl}E_0|\,ds .
\]

In particular, if \(|H|\le5.2\) T along the same \(0.05\ell\) radial segment, then
\(\ell\,\|\operatorname{curl}\operatorname{curl}E_0\|_{\infty,\Gamma}>
0.673\,\mathrm{T/s}\).
The second curl itself has units \(\mathrm{T/(m\,s)}=\mathrm{V/m^3}\). This is a necessary bound on a general geometry, not a way to synthesize a drive on this one. An arbitrary electrostatic change has zero second curl. The existence of a short positive interval follows from differentiability; its endpoint requires bounds on the remainder and cannot be identified with the 6.2 s burn deadline.

## Why even a large smooth drive fails on this particular wall

Every concentric **round** torus \(d=r\) inside the vessel, \(0<r<R\), has a point where \(H\cdot\nabla d\ne0\), provided its enclosed solid torus lies inside. To see this, assume \(H\) were everywhere tangent on one such torus. In its solid interior, \(\nabla\phi=e_\phi/\rho\) is a harmonic tangent field, where \(\rho\) is cylindrical radius and the guide axis \(\rho=0\) is outside. Set \(C\) so \(C\nabla\phi\) and \(H\) have the same longitudinal circulation. Their curl-free difference is a single-valued gradient since its only period is zero. It is divergence free and tangent on the boundary, hence its potential is constant by the homogeneous Neumann energy identity. Both harmonic fields are real analytic throughout the connected original vessel, which avoids the cylindrical axis, so \(H=C\nabla\phi\) there. Its longitudinal period is nonzero. Tangency of this field on the radial-graph wall would force its physical wall radius to be independent of \(\phi\). N-220 has a nonzero azimuthal Fourier frequency at every accepted amplitude. The contradiction proves the assertion for each radius individually. [Exact wall-mode and period check](../reasoning/2026-12-10-shaped-wall-equilibrium/wall-symmetries.md)

The smooth source \(S(r)\) takes different values at \(0.70\ell\) and \(0.75\ell\). By the mean value theorem there is an intermediate \(r\) with \(S'(r)\ne0\). On that same round level choose the point of transversality proved above. There

\[
 H\cdot\nabla\dot p_0=S'(r)\, H\cdot\nabla d\ne0 .
\]

This contradicts the along-guide component of \(\nabla\dot p_0=-\mu_0^{-1}(\operatorname{curl}\operatorname{curl}E_0)\times H\) for **every** electric drive with these launch spectra. An equivalent test uses only the static field-line identity \(B\cdot\nabla p=0\). Its right derivative at launch is \(H\cdot\nabla\dot p_0\) since \(\nabla p_0=0\), independently of \(\dot B_0\). At this fixed point \(B(t)\cdot\nabla p(t)\) therefore has a definite nonzero sign for all sufficiently small positive \(t\) under joint regularity. Any launch drive must separately respect Maxwell and wall constraints; allowing all smooth drives already yields this exclusion. The transversality proof gives no numerical lower bound on the along-line mismatch, which may decrease under weak shaping or dilation. A source prescribed on actual magnetic surfaces, a different initial field or different kinetic spectra changes the obstruction.

## A whole-vessel pressure derivative despite relaxation in the transition

At mixed points the isotropic superposition is generally **not** its common BGK target. The collision conserves total kinetic energy but can change the scalar pressure. Normalize counts \(N_s\), target defect \(D_{\rm eq}\) and kinetic energy \(U\) by \(n_0\), using keV for the two energy moments. At launch the matching temperature satisfies \(0.1\le\theta\le15\) keV by strict monotonicity of each thermal energy and convex mixing of the endpoint populations. Also \(U\le91.70\) everywhere by the endpoint inventory calculation. Summing the Jüttner estimate from N-279, and writing \(N=\sum_s N_s\), gives

\[
 \tfrac32 N\theta\le U,\qquad
 D_{\rm eq}
 \le \sum_s\frac{15N_s\theta^2}{8m_sc^2-6\theta}
 \le \frac{225\,N\theta}{8(510)-6(15)} <3.45 .
\]

Both \(D_{\rm eq}\) and the actual defect \(D_{\rm act}=\sum_s\int(K_s-q_s)f_s/n_0\) are nonnegative. With the specified common frequency \(\nu=1\,\mathrm s^{-1}\), the collision half-trace source is \(\nu(D_{\rm act}-D_{\rm eq})\). All accepted fusion events give a nonnegative **conditional mean** contribution for the same kinematic reasons as in the core. The mixed-region pressure rate is therefore greater than \(-18500\) Pa/s. This calculation uses the specific local energy-matching operator. Other relativistic BGK models have different equilibrating coefficients. [N-279 inventory estimate](shaped-wall-isobaric-causal-burn.md) · [Hwang, Lee and Yun on relativistic BGK mixtures](https://arxiv.org/abs/2306.05349)

Put \(V_1=2\pi^2R\ell^2\). The volume of a full ring \(d<u\ell\) is \(u^2 V_1\) in physical Euclidean coordinates, including the curvature factor. The region beyond \(0.75\ell\) is entirely cold. Thus

\[
 \frac1{V_1}\left.\frac{d}{dt}\int_\Omega p\,dx\right|_{0+}
 >140000(0.70)^2-18500\big((0.75)^2-(0.70)^2\big)
 =67258.75\ \mathrm{Pa/s}.
\]

This integrated estimate uses differentiation under the volume integral and is independent of the local pressure-gradient sign in the transition. In the original nonradiating pulse the protected cold collar stays at its initial traction and the conducting boundary fixes the magnetic cut flux. A static snapshot with those data would obey \(3\int(p-p_0)+\|B-H\|_2^2/(2\mu_0)=0\). The left side instead exceeds \(3(67000)t V_1\) joules for all sufficiently small positive times, since its first term has the stated right slope and its second is nonnegative. This volume witness and the path residual have different units and different boundary hypotheses. [N-228 cut-flux virial](shaped-wall-stress-obstruction.md) · [N-246 time-dependent momentum balance](shaped-wall-finite-pulse-virial.md)

**Nonradial mixtures.** Replace the weight by any smooth \(w(x)\in[0,1]\) using the same two spectra and local source laws. The derivative of each spatially varying spectrum is still even in momentum, and the local pressure-rate bounds still apply. Write \(V_h,V_m\) for the actual volumes of the hot and mixed regions. Then \(\int\dot p_0\ge140000V_h-18500V_m\) in SI. The same numerical \(67000 V_1\) floor holds if \(V_h\ge0.70^2V_1\), \(V_m\le(0.75^2-0.70^2)V_1\). Even with the whole complement treated as mixed, \(V_h/|\Omega|>37/317\) guarantees a positive result. Thus transferring \(w\) to actual magnetic surfaces can avoid the radial transversality argument, but the passive field and cold-wall loading still violate the force test for all sufficiently small positive times whenever this volume condition holds.

**A drive and an evolving wall traction.** The same initial pressure-volume derivative holds for any launch \(E_0\) compatible with regular kinetic traces: the electric scalar source vanishes by parity throughout. For the virial additionally keep a fixed vessel, \(B\cdot n=0\), its original cut flux (e.g. a PEC wall throughout), a divergence-free field, and enough regularity to differentiate the traction or its dilation moment. Let \(P=\int(p-p_0)\) and \(W=\int_{\partial\Omega}q(x-x_0)\cdot n\), with \(q=(p-p_0)+(|B|^2-|H|^2)/(2\mu_0)\). Then
\[
 W'(0)=\int_{\partial\Omega}
 \left[\dot p_w-\mu_0^{-1}H\cdot\operatorname{curl}E_0\right]\, (x-x_0)\cdot n\,dA .
\]
A sequence of static snapshots approaching launch would require \(W'(0)=3P'(0)\) if \(B\) is right differentiable in \(L^2\), since the squared field deviation starts quadratically. Already \(W'(0)<3P'(0)\) excludes such a sequence using only its nonnegativity. Thus zero change of the edge traction suffices, as does the weaker condition that its measured moment slope vanish. A smooth Maxwell-compatible drive supported a positive distance from an initially homogeneous cold wall collar is an example with zero moment slope by finite propagation; the charge constraint and the wall electric condition remain part of admissibility. For a drive reaching the wall, the PEC condition fixes the cut flux but does not fix tangential magnetic strength or guarantee a regular unchanged particle pressure trace. The displayed wall derivative supplies the required independent test in that case.

The N-261 hot electron drag has \(0\le dq/dK\le1\) and an energy debit at most 9.4 keV per initial pair per second through double nominal strength. With a right limit for the loss rate this still gives \(S_{\rm hot}>90500\) Pa/s at that same initial hot state. If the tritium-free cold endpoint is subjected to electron drag of nonnegative strength, its initial pressure rate is nonpositive, preserving a positive endpoint separation. This is a source sensitivity for those two initial states. The N-261 opacity and closure assumptions would need checking in the much denser N-279 edge. Cold-wall pressure can now change, and the preceding whole-vessel lower bound is specific to the nonradiating model. [N-261 radiative pressure and loss law](shaped-wall-radiative-pulse.md)
