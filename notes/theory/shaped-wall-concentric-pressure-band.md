# The prescribed circular pressure transition excludes every smooth static magnetic field

| Field | Value |
| --- | --- |
| ID | N-300 |
| Kind | Candidate exclusion by surface Hodge theory and an explicit nearby equilibrium |
| Addresses | G-1, G-2, G-8, Q-30, Q-39 |
| Depends on | N-220 for the filled vessel, N-250 for the regular-leaf equations, N-275 and N-285 for the fixed launch, N-299 for its two initial pressures |
| Produces | A field-independent obstruction on a round toroidal pressure band, a force-error bound for an outward pressure drop and a smooth warped Grad–Shafranov comparator |
| Status | Lean proves the complex rigidity from both surface equations, the radial force contradiction, the launch and robust-design consequences from their chart readouts, and the comparator PDE. The physical-coordinate reduction and its domain of validity are proved below. |
| Last updated | 11 December 2026 |

**The original dilute shaped-wall operating candidate fails exact static scalar-pressure equilibrium at ignition, at every finite dilation and for every choice of smooth solenoidal magnetic field.** The prescribed transition between its two thermal plateaus is a function of distance to a circular axis. This prescribes a full annulus of circular pressure tori, regardless of the shape of the outer vessel. Plasma currents, coil fields and toroidal flux can all be chosen freely in this test. One failure at ignition excludes the conjunction of the five design criteria throughout a pulse containing ignition. The nominal 1.5-second energy and species budgets remain meaningful kinetic results. [Fixed launch](shaped-wall-causal-burn.md) · [Operating specification](shaped-wall-protected-pulse-performance.md) · [Lean proofs](../../PlasmaLean/Design/ConcentricPressureBand.lean)

## A regular pressure torus determines the angular field

Let \(R_0\) be the cylindrical radius of the axis circle and \(r\) the Euclidean distance to it. In the band \(0<r<R_0\), use \(R=R_0+r\cos\theta,\ Z=r\sin\theta\), and ordinary laboratory azimuth \(\phi\). The Euclidean metric is \(dr^2+r^2d\theta^2+R^2d\phi^2\). Suppose the scalar pressure equals \(P(r)\) throughout a full band, \(P\) is continuously differentiable, \(B\) is continuously differentiable and solenoidal, and \((\operatorname{curl}B)\times B=\mu\nabla p\), \(\mu>0\). Work on an open subband where \(P'\ne0\).

Dotting force balance with \(B\) and its curl makes both tangent to each whole torus. The one-form of the tangential magnetic field is closed because the normal current vanishes. Solenoidality gives zero surface divergence because the normal field vanishes on a band and \(r\) has unit normal spacing. Thus its one-form is also co-closed. These are the regular-leaf conditions from N-250. Cardona, Duignan and Perrella prove the general weighted harmonic reduction on regular pressure surfaces. Here the weight \(1/|\nabla p|\) is constant on each leaf. Only this interior band must have a rotation-invariant geometry. [Cardona, Duignan and Perrella, Proposition 3.3 and Lemma 3.6](https://arxiv.org/html/2312.14368v2) · [Earlier leaf identities](shaped-wall-pressure-leaf-hodge.md)

On a fixed leaf put \(du=(r/R)\,d\theta\) and \(v=\phi\). Its metric is \(R^2(du^2+dv^2)\). If \(B_\theta,B_\phi\) are physical components along the unit vectors, its one-form is \(a\,du+b\,dv\) with \(a=R B_\theta,\ b=R B_\phi\). The closed and co-closed equations are \(a_v=b_u\) and \(a_u=-b_v\). Therefore \(a-ib\) lifts to an entire function of \(u+iv\). Its two real periods in the two independent directions give boundedness on the plane by compactness of a period rectangle. Liouville's theorem now gives

\[
 B_\theta=\frac{c(r)}{R},\qquad B_\phi=\frac{b(r)}{R}.
\]

The periods, hence both coefficients, can vary freely with \(r\). In particular, the full three-dimensional field has inherited laboratory rotation symmetry on this band. The proof uses neither a small-shaping expansion nor symmetry of the field elsewhere. In Lean, `leaf_constant` takes the two real derivative equations and uses Mathlib's complex differentiability criterion and Liouville theorem.

## Three values of the normal force

Write \(S=c^2+b^2\). The radial projection of magnetic tension is
\(-B_\theta^2/r-B_\phi^2\cos\theta/R\). This follows by differentiating the poloidal and azimuthal unit vectors. The radial projection of magnetic pressure is \(\tfrac12\partial_r(S/R^2)\) at fixed physical angles. Their difference gives

\[
 \mu P'(r)R^3=-\tfrac12 S'(r)R-\frac{R_0}{r}\,c(r)^2. \tag{1}
\]

Evaluate (1) at \(R_0-r,\ R_0,\ R_0+r\). The outer and inner values minus twice the middle value annihilate the affine right-hand side. The left-hand side gives \(6\mu P'R_0r^2\). This contradicts regularity. A \(C^1\) radial pressure in equilibrium must therefore be constant on the band. Force balance on a single isolated magnetic torus does not give this result. The three observations all use the same field and its actual radial derivative. [Static MHD and the axisymmetric Grad–Shafranov equation, §§8.3–8.4](https://lmig-math.github.io/AnIntroductiontoStellarators-Imbert-Ge%CC%81rard-et-al.pdf)

The actual launch has \(P(0.70\ell)=480652.9902\) Pa and \(P(0.75\ell)=0.0003204353268\) Pa. Every interpolating \(C^1\) radial pressure has some interior \(r\) with \(-\ell P'(r)>9{,}613{,}000\) Pa, by the mean value theorem. The whole intervening band lies strictly inside the shaped wall. These facts establish the exclusion without using a wall stress, kinetic time evolution, a magnetic-field ceiling or a particular choice of toroidal current. A gain-only or inventory-only operating specification does not prescribe this pressure interpolation. The exclusion applies when the **same** candidate is required to realize its prescribed preparation. [Initial pressures and physical plateau volumes](shaped-wall-dilute-launch-pressure.md)

The Lean theorem `no_dilute_launch` allows arbitrary angular field data on an open band. It proves the absence of any chart data satisfying the angular and radial static equations. `no_round_robust_design` composes this with the project's one-witness finite-pulse contract. The map from a physical \(B\) to its pressure-coordinate chart equations is the differential-geometric argument above. The operating contract supplies the preparation through its explicit physical realization map.

## An error bound and a construction that escapes it

Suppose the field and its curl still satisfy the two tangencies on the whole regular band. Let \(E_\pm\) be scalar pressure derivative minus normal magnetic force density in Pa/m at the inner and outer sides of one leaf, and let \(e\) bound their absolute values. Subtract the two versions of (1) after division by \(R\). For \(R_\pm=R_0\pm r\),

\[
 R_+^2 E_+-R_-^2 E_- =
 4R_0rP' +\frac{c^2 R_0}{\mu r}(1/R_+-1/R_-).
\]

For a decreasing pressure the two terms have the same sign. Hence \(e\ge 2R_0r(-P')/(R_0^2+r^2)\). The relative bound decreases at large aspect ratio. Exact tangency is required for this pointwise bound; measuring only a scalar pressure residual does not establish tangency for an approximate solution. The [pressure-perturbation estimate](../reasoning/2026-12-10-shaped-wall-equilibrium/round-pressure-stability.md) uses the integrated force instead and treats slightly warped profiles at a fixed vessel and finite magnetic energy.

In a straight periodic tube the same arbitrary \(P(r)\) is possible. Take a purely axial field \(B_z(r)=\sqrt{C-2\mu P(r)}\), choosing \(C\) above \(2\mu\sup P\). Its current is azimuthal, the net axial current is zero, and \(-B_z B_z'/\mu=P'\). Lean checks the differentiated identity. This explains why sending the toroidal major radius to infinity before enforcing exact force balance discards the obstruction.

There is a nearby exact local equilibrium after changing the shape of the pressure levels at finite major radius. Let

\[
 u=\frac{R^2-R_0^2}{2R_0},\quad
 \psi=\frac{\lambda}{2}(u^2+Z^2),\quad
 I(\psi)^2=I_0^2-2\lambda\psi,\qquad
 p(\psi)=p_0-\frac{\lambda\psi}{\mu R_0^2}.
\]

Choose \(\lambda\ne0\), restrict to a band with positive \(I^2,p\), and choose a smooth sign of \(I\). With \(B=(\nabla\psi\times e_\phi+I e_\phi)/R\), the Grad–Shafranov operator is \(\Delta^*\psi=\psi_{RR}-\psi_R/R+\psi_{ZZ}=\lambda(R^2/R_0^2+1)\). The residual \(\Delta^*\psi+II'+\mu R^2p'\) vanishes identically. Its levels are circles in \((u,Z)\). For \(x=R-R_0\), the exact coordinate displacement is \(u-x=x^2/(2R_0)\). A fixed uniform tolerance on the pressure-surface geometry cannot be ruled out by the exact obstruction across arbitrarily large aspect ratios. Lean differentiates this polynomial flux in both physical coordinates. The construction has axisymmetric poloidal flux and enclosed current. Realizing the original marked stellarator tori and wall with an admissible net current and compatible kinetic evolution remains open.
