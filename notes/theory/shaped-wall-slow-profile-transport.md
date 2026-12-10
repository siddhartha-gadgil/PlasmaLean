# Finite-pulse particle and kinetic-energy transport across a slowly varying profile

| Field | Value |
|---|---|
| ID | N-284 |
| Kind | Uniform kinetic moment and surface-crossing bounds for a finite pulse |
| Addresses | G-2, G-8, G-10, Q-39 |
| Depends on | N-220, N-258, N-275, N-279 |
| Dependency requirement | Fix one accepted template, smooth preparation, species, physical units and finite comparison time before dilating. Use the smooth nonradiating kinetic solution and its uniform local comparison estimate. |
| Produces | Per-species, energy-window-resolved signed number and lab kinetic-energy fluxes, normalized crossing bounds through every time prefix, and an actual outward transition-flow example |
| Status | Manuscript derivation from the local PDE comparison. Lean checks the functional, reflection, moment, surface, tolerance and departure implications. The PDE constants and sufficient dilation remain unevaluated. |
| Last updated | 10 December 2026 |

On the N-275 and N-279 pulses, the signed particle and kinetic-energy flux densities of **each** fuel and the electrons are uniformly \(O(\ell^{-1})\) across the whole transition, where \(\ell\) is the physical reference minor length. The same is true of born alphas. On each fixed-shape family with area \(O(\ell^2)\), the cumulative **absolute value of the local signed flux**, divided by an initially specified inventory or energy of order \(\ell^3\), is \(O(\ell^{-2})\) at every time up to the gate. A fixed thermal-energy band has its own bound, without any cancellation against fast particles outside that band. The original magnetic marks have exactly zero signed flux throughout the protected time. On a torus within the transition, the original tritons actually flow outwards for a short interval, and both powers of \(\ell\) are attained. [Nonuniform kinetic construction](shaped-wall-causal-burn.md) · [Pressure-matched preparation](shaped-wall-isobaric-causal-burn.md) · [Lean moment and transport estimates](../../PlasmaLean/Design/SlowProfileTransport.lean)

## A local comparison valid at every observation point

Fix one sufficiently weak N-220 template and its repeat number, one of the smooth hot/cold loading profiles, and a fixed physical time \(T\), here 6.2 s. Keep densities, temperatures, magnetic strength and the collision and reaction laws fixed. Choose a reference length \(L_0>0\) in metres and write \(s=\ell/L_0\). All inverse powers below concern this dimensionless \(s\). Constants may depend on the fixed data and on \(T,L_0\). At each observation point \(x\), freeze the initial mixture fraction and magnetic guide at their values \(w(d(x)/\ell),H_\ell(x)\). Denote the corresponding spatially homogeneous solution for species \(i\) by \(F_{i,x}(t)\). For this comparison \(x\) is a label held fixed while the homogeneous law evolves. It is isotropic in the lab frame at every time. Its fuel and ash populations may depart from a Jüttner law as the burn proceeds.

Take \(p_i^{\rm ref}=m_ic\), \(q=p/(m_ic)\), \(\gamma(q)=\sqrt{1+|q|^2}\), \(W(q)=\gamma(q)^5\). For a fixed positive reference density \(n_*\) write the dimensionless density \(\tilde f_i(t,x,q)=(m_ic)^3 f_i(t,x,m_icq)/n_*\), and scale \(F_{i,x}\) in the same way. The factors use genuine SI momentum and a physical mass. Conversion from the weights and variables used in local well-posedness changes constants by finite, species-dependent factors.

The N-275 continuation proof compares on a ball of fixed physical radius with the frozen homogeneous solution, after extending the initial perturbation smoothly on a larger ball and preserving the Maxwell constraints. The weighted mixed Sobolev norm of this initial perturbation is at most \(A/s\), uniformly in the ball centre. The local energy estimate and its fixed-time bootstrap therefore give at most \(A_T/s\) in the comparison norm throughout \([0,T]\) for every sufficiently large \(s\). Weighted derivatives of the homogeneous profile are bounded uniformly, including at zero tritium or zero alpha count, because the electrons keep the matching Jacobian nonsingular. All changes of guide, temperature fraction and curvature are those of the one actual pulse. In the protected cold collar the exact solution can be used directly. The cutoffs and cones keep the transition comparisons clear of the wall. The condition \(\ell\ge4\times10^{10}\) m checks N-275's causal separation, while the separate continuation threshold may be larger. [Local source, comparison balls and continuation](shaped-wall-causal-burn.md)

Here is the point-evaluation step. Use local dimensionless spatial coordinates \(y=(x'-x)/L_0\), and fix the momentum Hilbert space \(L^2(dq)\). Multiply \(W(\tilde f_i-\tilde F_{i,x})\) by a smooth spatial cutoff equal to one at the centre and supported in a fixed comparison cube. For any time the extended comparison agrees at the centre with the actual cone solution. Integrating \(\partial_{y_1}\partial_{y_2}\partial_{y_3}\) of this compactly supported Hilbert-valued function over a positive octant of that cube gives minus its value at the centre. Cauchy–Schwarz bounds the centre norm by the square root of the cube volume times the \(L^2(dy\,dq)\) norm of the mixed derivative. Differentiating the fixed cutoff costs only a constant. Thus, uniformly over observation points and times,

\[
\left\|W\{\tilde f_i(t,x,\cdot)-\tilde F_{i,x}(t,\cdot)\}\right\|_{L^2(dq)}
\le C_i(T)/s. \tag{1}
\]

Only three spatial derivatives enter this elementary evaluation estimate. One can instead use the embedding \(H^2(\mathbb R^3_y;L^2_q)\hookrightarrow L^\infty_yL^2_q\). The construction does not assert that the full phase-space norm of the homogeneous distribution integrated over all space is finite. It controls the difference on the extended local problem. [Weighted relativistic Vlasov–Maxwell estimates of Luk and Strain, §3](https://arxiv.org/abs/1406.0169)

## Signed number flux and lab kinetic-energy flux

Let \(n\) be any unit normal at any spatial point. In SI units the local observables are

\[
 n\cdot J_i=\int (v_i\cdot n) f_i\,d^3p,\qquad
 n\cdot Q_i=\int K_i(p)(v_i\cdot n) f_i\,d^3p,
 \qquad v_i=cq/\gamma,\quad K_i=m_ic^2(\gamma-1).
\]

Multiplying the integrands by any real measurable \(\chi(t,x,q)\) of modulus at most one that is even under \(q\mapsto-q\) gives the corresponding selected fluxes. Examples include the full population, \({\bf1}_{E_1\le K_i\le E_2}\), and bounded radial diagnostic weights. No momentum differentiability of a sharp energy cutoff is needed. Under reversal of momentum, the measure, frozen profile, energy and selection agree, while \(v_i\cdot n\) changes sign. The frozen signed flux therefore vanishes in every such window. Subtract that flux inside the momentum integral and apply (1) and weighted Cauchy–Schwarz. This gives

\[
\begin{aligned}
 |n\cdot J_{i,\chi}| &\le n_*c\,\frac{\pi}{\sqrt{128}}\,\frac{C_i(T)}s,\\
 |n\cdot Q_{i,\chi}| &\le n_*c\,m_ic^2\,\frac{\pi}{8}\,\frac{C_i(T)}s.
\end{aligned} \tag{2}
\]

Indeed \(\int (q\cdot n)^2(1+|q|^2)^{-6}\,dq=\pi^2/128\), and \(|(\gamma-1)(q\cdot n)/\gamma|\le |q\cdot n|\), whose squared integral with weight \((1+|q|^2)^{-5}\) is \(\pi^2/64\). In each integral angular averaging supplies \(4\pi/3\) times \(\int_0^\infty r^4(1+r^2)^{-k}dr=\tfrac12 B(5/2,k-5/2)\). The constants are for one normal component. Since (2) holds for every unit \(n\), the same bounds control the vector norms for each fixed even selection. Other bounded weights scale the right side by their uniform bound. The first right side has units particles per m² per second, the second W/m².

Equation (2) is species-by-species. A thermal fuel window and a separate electron window may be declared in advance with different endpoints. No cancellation between D and T, among species charges, or against a tail beyond the selected window is necessary. A detector that selects only particles moving outwards has positive signal even in the reference state. At the N-279 cold wall the charged *incident* kinetic power exceeds 817 GW/m² throughout, while ideal elastic reflection returns an equal outgoing power. The signed estimates coexist with this wall exposure. [One-way and deposited power of the pressure-matched wall](shaped-wall-isobaric-causal-burn.md)

The N-275 and N-279 cold traces contain identical normalized 0.1 keV Jüttner laws for deuterons and electrons. Their respective number densities per species are \(10^{13}\) and \(1.5\times10^{22}\ {\rm m}^{-3}\). Since one-way incidence is \(n\langle K|v|\rangle/4\) for either isotropic species, dividing N-279's 817–818 GW/m² by \(1.5\times10^9\) puts the combined N-275 charged incidence between **544.6 and 545.4 W/m²** at every material point throughout the protected time. This tightens the earlier 73 kW/m² upper estimate. The signed power is zero at both ideal specular walls. Neither incident value alone specifies deposited power for another reflection law.

Here \(Q_i\) is laboratory kinetic-energy transport, including convected energy. A comoving conductive heat-flux definition requires specifying a species or mixture velocity and its transformation, subtracting drift energy and pressure work according to that definition, and controlling the associated density and stress moments. A species velocity inferred by dividing by \(n_i\) requires a positive density floor. For a hard energy band defined in a *moving* frame one must also control the changed selection near the endpoints or estimate in that frame. Equation (2) directly covers lab-frame energy bands. It does not assign separate values to neoclassical and turbulent transport.

## Every time prefix and an entire family of surfaces

Choose fixed spatial control surfaces on the dilated device, for example a fixed-shape family of concentric round tubes cutting the transition, the actual marked tori or the actual material wall. Let \(\sigma_s\) be physical surface area, and require \(\sigma_s(S)\le A_0s^2\) uniformly over the chosen surfaces. Here \(A_0\) is in m² and already counts every toroidal repeat. Write \(j\) for one of the signed normal flux densities above and \(C_{\rm phys}/s\) for its upper bound. Then each prefix \(0\le t\le T\) obeys

\[
\left|\int_0^t\int_S j\,d\sigma_s\,du\right|
\ \le\ \int_0^t\int_S |j|\,d\sigma_s\,du
\ \le\ t C_{\rm phys}A_0 s. \tag{3}
\]

Absolute value is taken *after* the velocity integral but *before* integration over the surface and time. Sign changes between different parts of the surface cannot conceal a large local signed flux in this bound. Incoming and outgoing particles at one point can cancel. A moving material or moving control surface requires its own velocity in the normal crossing law; the actual marks considered here are stationary through the gate.

Let \(D_s\ge D_0 s^3>0\) be a predeclared reference stock in particles or joules as appropriate. It may be the initial inventory inside the control volume, where a verified lower bound holds, or an explicitly chosen common reference inventory. Dividing (3) by \(D_s\) gives \(TC_{\rm phys}A_0/(D_0s^2)\). For any positive target \(\delta\), take \(s>\sqrt{TC_{\rm phys}A_0/(D_0\delta)}\) and above the PDE and clearance thresholds. The same dilation works for any declared family with uniform constants, including simultaneous species and energy windows with their required denominator floors. No local inventory bound is implied for a selected band of zero mass, for initially absent alphas, or for a control volume shrinking to the central circle within the family. Such tests require a different positive normalization or individual radii.

For nested radial cuts of these preparations the small-radius issue can be settled directly. Take all concentric cuts inside \(d=.60\ell\), and outside them any fixed-template nested family enclosing that tube, with uniformly bounded reference areas, up to the actual material wall. Every inner cut has exactly zero signed flux and a strictly positive initial D, T or electron inventory for a predeclared lab-energy band of positive hot Jüttner measure. Every outer cut contains the common hot volume \(2\pi^2N(.60)^2L_0^3s^3\); multiply by the initial hot number or energy density in the same band to obtain \(D_0s^3\) explicitly. Thus (3) applies simultaneously at all positive radii when normalized by the *actual enclosed initial stock*, even when no uniform positive core-volume bound exists as the innermost radius tends to zero. An energy inventory additionally needs a positive kinetic-energy moment in the selected band.

Both original marked tori lie in the exactly homogeneous hot region, and the material edge in the exactly stationary cold region. On those surfaces the signed fluxes vanish identically for the declared windows, including for the actual kinetic solution. Equation (3) adds control on surfaces between them that meet the nonuniform transition. These intermediate surfaces need only be regular geometric cuts; their identification as magnetic invariant tori would require separate field information. The bound on charged crossings can supply the measured outward term in a finite-pulse control-volume test. Local energy exchange, electromagnetic work, reaction loss or gain, bin changes, external supply and the required temperature or density floors must be accounted on the same volumes. For example, exact zero signed core particle flux coexists with consumption of 4% of the original core fuel. [Combined number and kinetic-energy flux contract](../../PlasmaLean/Theory/Contract/CombinedPulseFlux.lean)

## A transition torus where tritons actually flow outwards

There is a regular \(\rho\in(.70,.75)\) with \(w'(\rho)<0\), since the smooth loading fraction decreases from one to zero across that interval. Fix that radius fraction and orient the round tube \(d=\rho\ell\) with unit normal \(n=\nabla d\). Initially the triton law is \(w(d/\ell)f_T^h(p)\), and no cold tritons are present in either preparation. At \(t=0\) the electric force vanishes and magnetic rotation annihilates the radial initial law. Both the BGK term and the selected reaction loss are radial, so their odd velocity moments vanish as well. Only streaming contributes to the first time derivative of signed flux. Isotropy gives

\[
\partial_t(n\cdot J_T)(0)=\frac{-w'(\rho)}{3\ell}\int |v_T|^2 f_T^h\,dp,\qquad
\partial_t(n\cdot Q_T)(0)=\frac{-w'(\rho)}{3\ell}\int K_T |v_T|^2 f_T^h\,dp .
\]

Both coefficients are strictly positive. The same identities hold after inserting a fixed nonnegative radial energy filter of positive hot triton measure away from zero speed. They are insensitive to the matching of *total* initial scalar pressure in N-279.

The positivity persists for a fixed short time independent of dilation. In the frozen comparison problem write the time derivative of the difference using the local kinetic–Maxwell equations. Each term contains either a difference, a spatial or momentum derivative of a difference, or a difference of the smooth moment and reaction sources. The reference and its required derivatives are uniformly bounded. Its frozen magnetic force annihilates the radial reference. In the uniform small tube, one time derivative therefore has the same \(O(s^{-1})\) estimate with one fewer Sobolev derivative. Differentiating once more uses the bounded first and second derivatives of the local source map, the uniform reference time derivatives, and at most two of the original mixed derivatives. The same cutoff point evaluation, with the initial \(k\ge10\), bounds the weighted \(L^2_q\) norm of the second time derivative of the difference at the centre by \(C'_T/s\). This argument applies at a fixed observation point with its own fixed reference and does not differentiate the spatially indexed family of references. Since the reference flux vanishes for all times, \(|\partial_t^2 j|\le C''_T/s\) on the selected torus.

Write its initial slope as \(\alpha/s>0\). For a sufficiently small fixed \(t_0\le T\), the measured flux obeys \(j(t)\ge \alpha t/(2s)\) everywhere on that torus for \(0\le t\le t_0\). For example impose \(2 C''_T t_0\le\alpha\). Its area is \(4\pi^2N\rho\ell^2\), and a fixed positive reference inventory proportional to \(\ell^3\) gives a positive lower bound proportional to \(s^{-2}\) on the normalized crossings through \(t_0\). Thus the large-dilation power in (3) is sharp on this actual transition family, although the exact marks have zero flux. The constants here establish existence of a finite operating margin for the specified smooth surrogate. They provide no evaluated physical size, experimental transport coefficient or all-time confinement statement.
