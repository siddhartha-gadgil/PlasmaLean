# Which wall spectra pass every normal-stress depth test?

| Field | Value |
|---|---|
| ID | N-402 |
| Kind | Simultaneous wall-spectrum feasibility, compact convex duality and kinetic examples |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-290 occupation duality, N-350 cold radial balls, N-392 material spectra, N-394 planar section kernel, N-398 curved finite-flight transfer |
| Requires | Planar specular material, constant nonzero tangent guide, stationarity and vanishing normal force for the all-depth inequalities. The exact alternative uses fixed compact momentum supports and weakly compact species search classes. |
| Produces | Necessary and sufficient dual certificates for the simultaneous inequalities, a strict two-depth obstruction invisible to every individual depth, and smooth nongyrotropic spectra passing all depths at the nominal launch pressure and measured wall limits. |
| Status | The transport reduction, compact search classes and explicit distributions are manuscript arguments. Lean proves compact feasibility, strong separation, the cap bound, the two-band inequalities and launch margins. |
| Last updated | 11 December 2026 |

Testing one depth at a time can give a wrong feasibility answer even if the trial spectrum at each depth has the correct particle numbers, raw pressures and current. Two explicit momentum bands below pass every individual test by choosing the appropriate band. An equally weighted sum of two depths excludes *every* admissible mixture of those bands. Conversely, the launch measurements at the original material density admit smooth nongyrotropic spectra that pass **every** depth, with gross incidence below **596 W/m²**. The simultaneous test therefore excludes some searches and leaves concrete alternatives. [Planar momentum comparison](shaped-wall-canonical-belt.md) · [Original material counts](shaped-wall-gyrotropic-isobaric-slab.md)

## Transport and pressure

Take the half-space \(x\ge0\), field \(B e_z\) with \(B\ne0\), zero electric field, and a homogeneous wall trace, or tangential averages in a periodic plane. For species \(s\), let \(a=|p_x|\), \(b=\operatorname{sgn}(q_s B)p_y\), \(d_s=|q_sB|x\) and \(\gamma_s=\sqrt{1+|p|^2/(m_s c)^2}\) at the wall. The canonical tangential momentum, total momentum radius and field-parallel momentum are conserved on a magnetic flight. The normal momentum magnitude at the section is \(\sqrt{(a^2+2d_s b-d_s^2)_+}\). On either branch the Jacobian from wall momenta to section momenta contributes \(a/\sqrt{a^2+2d_s b-d_s^2}\) wherever the square root is positive. The full normal stress kernel propagated from a stationary specular wall, expressed as a cost per wall particle, is

\[
 k_s(x,p)=\frac{a}{\gamma_s m_s}\sqrt{(a^2+2d_s b-d_s^2)_+},\qquad
 w_s(p)=k_s(0,p)=\frac{a^2}{\gamma_s m_s}.
\]

Integrate over **both** signs of wall normal momentum in these formulas. Each of the two section signs corresponds to a different time since the preceding material launch. Specularity gives both branches the same stationary wall density. After tangential averaging, translations along the flat wall preserve its area measure. Additional particles on orbits missing the material contribute nonnegative interior normal stress. Stationary normal momentum balance with zero normal body force and the physical boundary momentum flux gives the necessary inequalities

\[
 \sum_s\int \Delta_s(x,p)\,d\mu_s(p)\le0\quad (x\ge0),\qquad
 \Delta_s=k_s-w_s .
\]

Here \(\mu_s\) is the wall number density in physical momentum space. The physical derivation uses regular traces such as bounded densities. For searches over ideal measures the same continuous kernels define their relaxed tests. For example a measure exactly at grazing carries zero normal stress; an independent density readout for such a measure needs a specified trace model. Matching the normal moment at every depth by *one* distribution on invisible orbits poses a further kinetic problem. [Orbit branches and weak boundary momentum](shaped-wall-canonical-belt.md)

## Finite certificates for the full family

Choose finitely many species and compact momentum supports \(K_s\) invariant under normal reflection. A capped species may have any specular \(0\le f_s\le g_s\) on \(K_s\), with \(d\mu_s=f_s\,d^3p\). An uncapped species with prescribed count \(n_s\) may instead range over all specular positive Radon measures of mass \(n_s\) on its nonempty support. Use the electron spin ceiling when the physical model calls for it. For ions a finite density bound can define a chosen numerical search class; alternatively the uncapped measure class is a relaxation of an unrestricted ion *density* search. A limiting measure could be singular. Additional finite reflection symmetries can be imposed by averaging each linear readout over that symmetry group.

Prescribe a vector of equalities \(\sum_s\int A_s\,d\mu_s=B_0\) and upper limits \(\sum_s\int H_s\,d\mu_s\le U_0\), with continuous coefficients. Examples include counts, raw species pressure \(|p|^2/(3\gamma_s m_s)\), current \(q_s p/(\gamma_s m_s)\), and one-way kinetic power \(K_s^{\rm kin}|p_x|/(2\gamma_s m_s)\). The factor one half in this last expression uses the specular symmetry and the full momentum volume. A thermometer upper bound is the linear inequality \(p_s-T_{\max} n_s\le0\). The normal current averages to zero under specularity. Average all coefficients over normal reflection before using the following formula.

For a finite list \(x_1,\ldots,x_J\), arbitrary real equality multipliers \(\lambda\), and nonnegative upper-limit and depth multipliers \(\eta,t_1,\ldots,t_J\), form the signed momentum cost

\[
 L_s(p)=\lambda\cdot A_s(p)+\eta\cdot H_s(p)+\sum_{j=1}^J t_j\Delta_s(x_j,p).
\]

Define its minimum over each unrestricted species class by

\[
 M_s(L_s)=
 \begin{cases}
 \displaystyle\int_{K_s}g_s\min(L_s,0)\,d^3p,&\text{capped densities},\\[4pt]
 n_s\min_{p\in K_s} L_s(p),&\text{fixed-count positive measures}.
 \end{cases}
\]

A capped species fills the negative-cost set and leaves the positive-cost set empty. Its required count, if prescribed, appears among the equalities. An uncapped species can distribute mass on a minimizing reflection orbit. The **complete alternative** is that the data admit a spectrum satisfying every depth if and only if

\[
     \sum_s M_s(L_s)\ \le\ \lambda\cdot B_0+\eta\cdot U_0
\]

for every such finite list and choice of multipliers. Thus one strict reverse inequality certifies an empty search class. The units of the multipliers match the readouts they combine. The weights \(t_j\) may be normalized to sum to one when their total is positive and the *other* multipliers are rescaled with them. A certificate with all \(t_j=0\) can already refute the wall readouts.

To prove completeness, the capped measures form a weak-* compact convex set. They lie in a bounded ball of the dual of \(C(K_s)\), and positivity, domination by \(g_s d^3p\), and reflection symmetry are closed against continuous test functions. Fixed positive mass and symmetry are likewise closed for uncapped measures. The finite product is compact. Every moment and each fixed-depth inequality is weak-* closed. If the simultaneous system is empty, the finite-intersection property gives finite depths for which the same readouts are infeasible, allowing the empty list if the readouts alone conflict. Their joint moment image is compact and convex. It is disjoint from \(\{B_0\}\times(-\infty,U_0]\times(-\infty,0]^J\) in finite-dimensional readout space. Strict separation gives a linear functional whose infimum on the image exceeds its supremum on that target. The coefficients on the downward-unbounded coordinates must be nonnegative. Its supremum on the target is the displayed right-hand side and its infimum over the species product is the left-hand side. Conversely, direct integration of any feasible spectrum precludes a strict certificate. This also covers boundary-only feasibility with saturated readouts. [Mathlib strong separation](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/LocallyConvex/Separation.html#geometric_hahn_banach_compact_closed) · [Scalar occupation dual in the wall problem](shaped-wall-fermion-wall-pressure.md)

There is a quantitative depth grid. If \(|p|\le R_s\), choose \(X=\max_s 2R_s/|q_sB|\); every section kernel beyond \(X\) vanishes. On \([0,X]\), the discriminant changes by at most \(2|q_sB|(R_s+|q_sB|X)|x-x'|\). The inequality \(|\sqrt{u_+}-\sqrt{v_+}|\le\sqrt{|u-v|}\) therefore bounds the change in the *integrated* depth cost by \(C\sqrt{|x-x'|}\), uniformly over the spectra, where

\[
 C=\sum_s N_s\frac{R_s}{m_s}\sqrt{2|q_sB|(R_s+|q_sB|X)}.
\]

Use the count bound \(N_s=g_s|K_s|\) or the fixed number \(n_s\). A mesh with covering radius \(h\) and residual \(\epsilon\) covers the continuum with residual at most \(\epsilon+C\sqrt h\). Rounding the depths of a strict certificate changes its uniform cost bound by at most \((\sum_j t_j)C\sqrt h\), so a sufficiently fine mesh preserves exclusion. Finite positive measures of depth weights can be discretized the same way. For momentum discretization, uncapped fixed-count measures can be approximated weakly by atoms on fine nets; for capped densities on cells use their own cell averages with respect to Lebesgue volume, preserving count and cap. On compact supports all the readout coefficients and the joint section kernel are uniformly continuous. These approximations control moment errors uniformly over depth, but an exact saturated equality can require a fresh argument before claiming an exact gridded witness.

## Two separate depth tests can miss the same obstruction

Here is a smooth search class in which **no individual depth proves exclusion**. Work first in one species with a chosen momentum unit \(p_0\) and dimensionless depth \(d=|qB|x/p_0\). For trace laws even separately in \(p_x,p_y,p_z\), group both signs of the perpendicular tangent momentum and put \(a=|p_x|/p_0\), \(b=|p_y|/p_0\). Their mean normal momentum factor at the section is

\[
 S_d=\tfrac12\big[\sqrt{(a^2+2db-d^2)_+}+\sqrt{(a^2-2db-d^2)_+}\big].
\]

The excess stress per particle in that pair is \(p_0^2a(S_d-a)/(\gamma m)\). If both radicands are nonnegative, concavity of square root gives \(S_d\le a\). If the smaller is negative, \(2db-d^2\le3a^2\) suffices for the same result, since the remaining square root is at most \(2a\).

Allow only boxes \(0.99s\le a\le1.01s,\ 4.99s\le b\le5.01s\) with \(s=1\) or \(s=50\), still with the indicated reflection symmetries. For each box, \(S_d\le a\) when \(d\le0.25s\) or \(d\ge11s\). In the first interval \(2db\le2.505s^2<3a^2\); in the last, \(2db-d^2\le0\). The only possible violation windows, \((0.25,11)\) and \((12.5,550)\), are disjoint. At its own marked depth \(d=5s\), however, \(a^2+10sb-25s^2>25a^2\) on each box. The single retained square root gives \(S_{5s}>2.5a\). The other marked section has nonnegative normal stress. Thus the **sum** of the excess stresses at \(d=5,250\) is greater than half the wall normal stress on *either* box. A positive count in their union gives a strictly positive integrated separator regardless of its mixing weights.

The two witnesses for the separate depths can have identical raw density, pressure and current. Choose identical smooth radial number marginals supported between radii \(300p_0\) and \(301p_0\). On each radial sphere put a smooth distribution strictly inside the desired \((a,b)\)-box, with both choices of the field-parallel momentum. These are regular angular charts since \((1.01^2+5.01^2)50^2<300^2\). Reflect in all three components. The scalar pressure then depends only on the shared radial marginal, and each current is zero. Normalize to the same positive count, choosing it small enough to respect any specified finite positive occupation cap. A common heat upper bound holds by taking the larger of the two finite powers. If neutrality is required, use multiple species with balanced counts, choosing their units proportional to \(|q_sB|\) so that the two marked *physical* depths coincide. This is a separation example on the prescribed support and symmetry class; it does not exclude unrestricted momentum supports.

## A material spectrum passing every depth at the nominal launch

Use smooth radial cold balls of the original electron density \(n_*=1.505\times10^{22}\) m⁻³ and D and T densities \(n_*/2\) each. Their total one-way power is below 595.001 W/m² including the stated smoothing reserve. For each radial law the spatially homogeneous stationary distribution in the planar guide realizes the same normal stress throughout. The visible subset at any depth therefore contributes at most the material stress. [Cold-ball quadrature and smoothing](shaped-wall-gyrotropic-isobaric-slab.md)

For each species add a separate smooth, even-in-each-component shell around the two field directions, supported where \(0<|p_y|<|p_x|<10^{-15}|p|\). Take its angular profile nonzero on a smaller compact angular patch with these inequalities and symmetric images. The shell is nongyrotropic. Every tangent-sign pair has \(2db-d^2\le b^2\le a^2\), hence obeys the all-depth stress bound. For any fixed positive aperture the available volume on \(M<|p|<2M\) grows as \(M^3\), so a full-count shell can have arbitrarily small peak density and arbitrarily large mean raw pressure per particle for large finite \(M\). Choose disjoint radial supports from the cold balls.

For each species separately mix its full-count radial law and full-count shell to give raw pressure per particle \(p_*/(2n_*)\), with \(p_*=480652.9902\) Pa. This is about 99.67 eV and the cold balls are below it. Densities and zero currents persist. The total pressure is exactly \(p_*\). Since \(K^{\rm kin}\le p\cdot v\), \(|v_x|\le10^{-15}c\) on the shells and half of an even trace is incoming, the combined shell power is at most \((3/2)c10^{-15}p_*<0.217\) W/m². Thus **all depths**, all three species thermometers, neutrality, zero current, the electron occupation bound and the launch pressure coexist below 596 W/m². The physical polarization is the direction of the magnetic field at the planar material. This is a test-feasible wall spectrum. A self-consistent interior lift, first-principles stability, later core pressure at the original density, and the 1.5 s performance readouts require additional work. [Current and pressure requirements of the shaped pulse](shaped-wall-integrated-incidence.md)

For a time-dependent flat trace each section branch instead samples its material departure at the retarded time \(t-\tau_\pm\); only include a preceding material launch inside the available history. Integrate the two branches separately in the full-momentum formula. A uniform wall lower envelope can be propagated along each branch with its guaranteed survival in a positive-gain model. Stored slab momentum, body forces and time-varying material stress then enter the integrated momentum equation. For a curved material the transverse compact portions of individual first flights can be transferred with sufficiently large finite dilation, as in N-398, including Jacobian, curvature and section-tilt errors. A finite, strictly separating depth witness can be robust to controlled errors if the actual spectra, survival, physical sections and momentum budgets are compatible. Compact duality alone does not transfer every grazing direction, an unbounded support limit, or the entire stationary family to a shaped finite pulse. [Curved physical transfer](shaped-wall-curved-belt-momentum.md) · [Lean declarations](../../PlasmaLean/Design/WallDepthDuality.lean)
