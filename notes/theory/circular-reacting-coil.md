# A reacting pulse on the corrected coil and a density obstruction at the plasma edge

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-467` |
| Title | A reacting pulse on the corrected coil and a density obstruction at the plasma edge |
| Kind | proof |
| Addresses | `G-1`, `G-2`, `G-7`, `G-8`, `G-10`, `Q-26`, `Q-27`, `Q-28`, `Q-43` |
| Depends on | [Coil formalization](circular-formalization.md), [N-462](circular-isobaric-burn.md), [N-465](circular-buffered-core.md), [N-466](circular-planar-continuation.md) |
| Dependency requirement | Choose the equilibrium first, with positive winding thickness. Keep its prescribed magnetic field and the controlled kinetic law under spatial dilation. |
| Produces | A common equilibrium and kinetic launch, nested control tori and a necessary restriction on the profile floors |
| Difficulty | Research. Pressure interfaces, planar limits, uniformity at arbitrarily small radii and the physical vacuum step |
| Status | Informal mathematical theorem for the specified model |
| Lean evidence | [GraphMetric.coil_joint_performance](../../PlasmaLean/Design/CircularMovingGraphBurnJoint.lean), [GraphMetric.coil_equilibrium_weak](../../PlasmaLean/Design/CircularMovingGraphCoilWeak.lean), [SpatialFamily](../../PlasmaLean/Design/CircularMovingGraphPulseFamily.lean), [Bosch.pulse](../../PlasmaLean/Design/CircularMovingGraphBurnBoschPulse.lean), [Operating.spec](../../PlasmaLean/Design/CircularMovingGraphBurnContract.lean). The spatial implication and obstruction are informal. |
| Audit evidence | Checked the side representatives, common deformation, pressure normalization, period scaling and scope of the operating specification. The harmonic cuts use the two-dimensional Dirichlet results linked in §2. |
| Last updated | 2026-12-27 |

## Purpose

Can the magnetic input to the planar argument be supplied by the **same** finite winding that balances the launch pressures? Yes. We also give a reason to put the pointwise core inside the pressure steps. A lower bound near the outer step can fail within arbitrarily short times, even in an arbitrarily large device.

## 1. Geometry of one witness

Use $J_0=1.602176634\cdot10^{-16}$ joules per keV, $n_*=10^{20}\,{\rm m}^{-3}$ and any fixed $\mu>0$. Set
$$
 p=30J_0n_*=480652.9902\ {\rm Pa},\qquad
 q=0.9p=432587.69118\ {\rm Pa}.
$$
Choose any reference meridional bound $\tau>0$. Apply the [joint theorem](../../PlasmaLean/Design/CircularMovingGraphBurnJoint.lean) at $\mu,\tau$. Its [full family](../../PlasmaLean/Design/CircularMovingGraphBurnJointFamily.lean) retains the [weak coil theorem](../../PlasmaLean/Design/CircularMovingGraphCoilWeak.lean) at $\mu,p,q,\tau$ and the two nominal homogeneous layers with those exact pressures. Fix a positive thickness $\rho$ from its punctured right neighborhood of zero and take the amplitudes, geometry, traces and fields given together there. No uniform estimate in $\rho$ is required.

Write $C$ for the union of the winding tubes, $J$ for their current density, $H$ for their Biot–Savart field and $v$ for the trace data. The two corrected interiors are $A$ and $O$ in order of inclusion. By [the actual definitions](../../PlasmaLean/Design/CircularMovingTraceBalance.lean) the field $X$ and pressure $P$ are
$$
 (X,P)=
 \begin{cases}
 (v.F,p)&\text{in } A,\\
 (v.G,q)&\text{in } O\setminus A,\\
 (H+v.\mathrm{correction}.Y,0)&\text{outside } O .
 \end{cases}
$$
Use these full physical fields. In particular the traces include the common field multiplier used to obtain the pressure jumps. On both faces the normal components vanish and the outside minus inside squared field is $2\mu$ times the pressure drop. The weak stress equation holds on $C^c$.

The [domain conditions](../../PlasmaLean/Design/CircularStressStackWeak.lean) and the additional strict inclusions of the trace data give open sets with compact closures,
$$
 \overline A\subset O,\qquad \overline O\subset\operatorname{int}K,\qquad K\subset C^c .
$$
For the last inclusion use the spatial family at unit scale. The [reference faces](../../PlasmaLean/Design/CircularMovingGraphReferenceStack.lean) have two-sided collars with the chosen inside and outside. The same ambient diffeomorphism carries both faces and both bounded interiors to the corrected ones, so these compact embedded tori are the full boundaries. See also [the corrected surface construction](../../PlasmaLean/Design/CircularMovingGraphCoilWallExists.lean). There is ample regularity for $C^2$ collars. In particular $0<|A|<|O|$. The representatives on the first two regions are $C^1$ in open neighborhoods of their respective closures by the side vacuum conditions. The correction is $C^1$ and $H$ is vacuum off $C$.

Choose $b>0$ below the tubular radius of $\partial O$ and below half the distance from $\overline O$ to $(\operatorname{int}K)^c$. The domain
$$
 D=\{x:\operatorname{dist}(x,\overline O)<b\}
$$
has a $C^2$ wall, $\overline D\subset\operatorname{int}K$, and gap $b$ from the outer pressure face. Its wall is grounded and absorbing in the kinetic model. Both pressure interfaces transmit particles. No regularity of $\partial K$ enters.

## 2. Filling the vessel with control tori

The kinetic ledger uses nested measurements. The following construction avoids assuming that invariant magnetic surfaces fill the equilibrium. It gives a continuous nesting with smooth individual cuts of positive volume, smooth dependence on the label within each layer and one-sided regularity at the joins.

Work first **before** the ambient deformation. Each reference torus has [cylindrical parametrization](../../PlasmaLean/Theory/Fields/FormFluxSurfacePeriods.lean)
$$
 (\vartheta,\varphi)\longmapsto
 (R(\vartheta,\varphi)\cos\varphi,R(\vartheta,\varphi)\sin\varphi,z(\vartheta,\varphi)),\qquad R>0 .
$$
Thus each fixed $\varphi$ gives a smooth embedded Jordan curve in the half-plane $(R,z)$, $R>0$. Its inside stays in that half-plane by the minimum of $R$ on the boundary. The swept disks are the bounded side. Indeed local collars identify adjacent disks, so their union over angles is open and connected with boundary the torus. Exterior points in each section can be joined to infinity there. The bounded component selected in the coil theorem must therefore be this swept interior. Strict nesting gives nested disks at every angle.

Choose a smooth periodic point strictly inside the small disk at each angle. For instance move a fixed parameter point of its boundary a sufficiently small uniform distance along the inward planar normal. Compactness gives a uniform positive collar and room for a disk of fixed small radius about this point. Fill that central disk by concentric circles. This selects a geometric center curve for the measurements.

In each of the two remaining annuli solve the planar harmonic Dirichlet problem with boundary values zero on the inner curve and one on the outer curve. The solution $u$ depends smoothly on the angle. Locally extend the two varying boundaries by normal graphs cut off in disjoint collars, pull back to a fixed smooth annulus and invert the zero-boundary elliptic operator on Hölder spaces after subtracting a smooth lift. Invertibility persists by the Neumann series and uniqueness glues the local answers periodically. See [Bertrand and Gong, Proposition 1.1](https://people.math.wisc.edu/~xgong/bertrand-gong.pdf#page=2).

There are no critical points. The Hopf lemma gives a nonzero normal derivative on both curves. The winding numbers of $u_R-{\rm i}u_z$ with the annulus on the left are $-1$ and $+1$ from the two normal turns. The argument principle gives zero zeros of this holomorphic function, in agreement with [Magnanini, Theorem 3.1](https://rendiconti.dmi.units.it/volumi/48/006.pdf#page=14). The flow of $\nabla u/|\nabla u|^2$ from each inner curve parametrizes all its level circles smoothly in $\varphi$ and the level. Their union over angles gives the intermediate tori.

Apply the common ambient diffeomorphism to the entire nesting. Continue beyond $\partial O$ by parallel surfaces at distances less than $b$. Enclosed volume increases continuously and strictly, with a positive derivative in each regular layer, by the change of variables formula. Relabel by volume. In particular the cut enclosing half the volume of $A$ has closure compactly inside $A$. The axis is a limiting label of zero volume. For physical dilation take the images of all these sets under $x\mapsto Lx$. Re-evaluating a component definition with a fixed seed point after dilation could select the wrong component.

Independently, the [two marked magnetic tori](../../PlasmaLean/Design/CircularMovingGraphPulseSpatial.lean) have their outer enclosed closure compactly inside $A$. They and the region between them also qualify for the buffered estimates below. The geometric cuts used for accounting need no tangency property.

## 3. Dilation and the planar hypothesis

[SpatialFamily](../../PlasmaLean/Design/CircularMovingGraphPulseFamily.lean) gives, for $L>0$ and scaled sets $A_L=LA$, $O_L=LO$, $D_L=LD$, $C_L=LC$,
$$
 \rho_L=L\rho,\quad I_{k,L}=L I_k,\quad J_L(x)=L^{-1}J(x/L),\quad
 H_L(x)=H(x/L),\quad B_L(x)=X(x/L),\quad P_L(x)=P(x/L).
$$
The Biot–Savart kernel contributes $L^{-2}$, the density $L^{-1}$ and the volume $L^3$. Each stress divergence acquires a common factor $L^{-1}$. The mounts are dilated, the tubes stay disjoint and clear of $LK$, and the current vector is nonzero with positive-volume current support. The exterior zero period remains zero. The absolute inner meridional bound scales to $L\tau$ because the curve tangent scales by $L$. This family incurs growing total currents, dimensions and field energy. Choosing a reference geometry anew at each $L$ would require new uniform estimates.

The one-sided representatives give a common bound on $B_L$ throughout $D_L$. For any sequence $L_j\to\infty$, choose points $a_j$ on one reference face and rotations $R_j$ sending $e_3$ to the outward normals there. Pass to convergent subsequences of both. If $d$ is signed distance, positive outside, then on each fixed ball $|y|\le R$,
$$
 L_j d(a_j+R_j y/L_j)=y_3+O_R(L_j^{-1}).
$$
Thus $R_j^T B_{L_j}(L_j a_j+R_j y)$ converges to the two constant rotated traces on the corresponding half-balls in local $L^1$. Outside a strip of volume $O_R(L_j^{-1})$ use uniform side continuity, and inside use boundedness. The other face and the wall escape every such ball. This verifies precisely the magnetic hypothesis of [N-466](circular-planar-continuation.md). Shrinking physical mollifications preserve this convergence by local $L^1$ contraction and approximation of the limiting step.

## 4. Launch, reference cells and transport

Launch the radial compact laws of [N-462](circular-isobaric-burn.md), with deuteron, triton and electron densities $(1/2,1/2,1)Nn_*$ and no products initially. Take $N=1$ on $A_L$, $0.9$ on $O_L\setminus A_L$ and zero elsewhere. The mean kinetic energy is 22.5 keV per particle. The isotropic pressure is exactly $(2/3)\cdot2\cdot22.5J_0Nn_*=P_L$ and the initial grounded electric field vanishes. The radial neutral launch itself carries no sheet current. The interface currents belong to the prescribed equilibrium.

Use the smooth [incident window](../../PlasmaLean/Design/CircularMovingGraphBurnCalibrateSmooth.lean), [relative gate](../../PlasmaLean/Design/CircularMovingGraphBurnBoschChannel.lean), [nominal parameters](../../PlasmaLean/Design/CircularMovingGraphBurnBoschNominal.lean) and the activated law of [N-465, §2](circular-buffered-core.md). In global $n_*$ units the binary coefficient is $0.01$, hence $0.01N$ in the units of each cell. The measured charged energies 45 and 40.5 lie beyond the interpolation thresholds 44 and 41. The cell cooling powers are multiplied by $N$ on conversion to global units. Commands after launch are evaluated on the actual local moments.

On the homogeneous curves activation is one. The fast products stay within the transfer plateau by the directionwise energy bounds and the homogeneous loss law. Their mean while present is at least 3500 keV, so the minimum in the deposited power selects $3400J_{\rm tr}$. The bounded fuel equations and scalar reservoirs have unique solutions on their operating range by the integral Lipschitz estimate. Radiality removes the angular and magnetic terms, and the calibrated electron mixtures realize the two moment relaxations. This identifies the homogeneous comparison with the one used for the checked burn. The same launch calibration can be used in both layers since the mean energy of the cut Gaussian is strictly increasing in its temperature parameter.

The joint theorem verifies the measured cell volumes, jumps and homogeneous performance on the witness in §1 for a supplied safe plant. Its pressure integral scales by the volume factor, giving
$$
 \int P_L\,dx=30J_0 n_* \big(|A_L|+0.9(|O_L|-|A_L|)\big).
$$
The tori, high-frequency stability estimate and finite stability reduction in the same witness do not imply a sign for the remaining finite form.

For the angular laws of N-466, including $\nu_s=c_s/|v|^3$ with fixed $c_s>0$, its conclusion now applies for every sufficiently large dilation at fixed duration $S$ with the specified schedules. The result is a reacting solution with full Dirichlet electrostatics and prescribed magnetic field. The wall gap $Lb$ eventually exceeds $Q_*S$ for the common speed cap $Q_*$. Kinetic incidence vanishes. For the stepped reference $F$, uniformly through the pulse,
$$
 \|E(t)\|_2^2+\sum_s\|f_s(t)-F_s(t)\|_2^2=O_S(L^2),\qquad
 \sum_s\|f_s(t)-F_s(t)\|_1=O_S(L^{5/2}).
$$
The second estimate follows by Cauchy–Schwarz on the speed ball and scaled vessel. The same absolute integrated error holds for bounded moments and Lipschitz ledger rates on this ball. The evolving stress is thus close in volume average. Exact pressure balance after launch is a property of the homogeneous comparison. The estimates for internal first exits in [N-465, §5](circular-buffered-core.md) also apply on fixed smooth cuts scaled with the geometry.

For $9.75\le S\le10$ seconds weight the two reference accounts by their initial electron counts. Each absorbed denominator includes the 50 keV preparation cost per electron. The strict lower bounds 13.08 for release and 2.33 for net deposition relative to absorbed input in N-462 transfer to lower bounds 13 and 2.3 for the corresponding spatial ratios for all sufficiently large $L$. These are two readings of the same burn. No electrical output is asserted.

Let $W$ range over all positive-volume nested cuts through $O$. For $|W|\ge|A|/2$, the global estimates give relative errors $O_S(L^{-1/2})$ in fuel and electron inventories on $LW$. For the smaller cuts use uniform essential convergence throughout the common half-volume subcore from §2. Their absolute errors are $o(1)|LW|$ uniformly even at arbitrarily small radii. This works also for centered energy. The function $|j|^2/n$, extended by zero at vacuum, is Lipschitz on $|j|\le Q_* n$ by its derivative bounds $2Q_*$ and $Q_*^2$ on this convex cone. These bounds apply to local moments and to their integrals over pieces.

## 5. Why an unbuffered profile floor fails

[Operating.spec](../../PlasmaLean/Design/CircularMovingGraphBurnContract.lean) stops the core profile requirement at half the inner volume. Consider the **stronger** demand that the fuel and electron density floors $0.38n_*$ and $0.76n_*$ hold all the way to the original plasma edge, either almost everywhere or on every inward parallel surface in surface average. At each fixed finite $L$ admitting the solution above, this stronger demand fails at arbitrarily early times.

Take signed distance $d$ to $\partial O_L$ in its collar, negative inside, with outward normal $n$. Let $f^0$ be one species' radial shell launch in $n_*$ units. For a nonnegative smooth $\psi$ compactly supported in $(-a,0)$, the weak equation gives
$$
 \int \psi(d(x)/t) f(t,x,v)\,dx\,dv
 =
 \int \psi(d(x+tv)/t) f(0,x,v)\,dx\,dv+O_L(t^2).
$$
Indeed at time $s\in[0,t]$ test with $\psi(d(x+(t-s)v)/t)$ times a smooth radial speed cutoff equal to one around the common support of particles and sources. Extend by zero beyond the collar. Free streaming cancels. The first two velocity derivatives are uniformly bounded since $(t-s)/t\le1$. For each velocity the spatial support has volume $O_L(t)$. The Lorentz and electric forces are bounded there, and the spherical Laplacian on this test is $O(r+r^2)$ at speed $r$, so even inverse-cube scattering is integrable against the phase box. These terms and bounded compact sources thus cost $O_L(t^2)$ after time integration. Smooth approximation justifies the $C^2$ distance test. Narrow time continuity gives the endpoint formula.

Put $x'=x+tv=y+tu n(y)$, $y\in\partial O_L$. After division by $t$ the collar Jacobian tends to one and the initial inside condition converges almost everywhere to $v\cdot n(y)>u$. Dominated convergence and radiality give the limit
$$
 |\partial O_L|\int\psi(u)\left(\int_{v_3>u}f^0(v)\,dv\right)du.
$$
The weighted collar volume divided by $t$ tends to $|\partial O_L|\int\psi$. As $u\uparrow0$, the inner velocity integral tends to half the launch density, namely $0.225$ for either fuel and $0.45$ for electrons. Choose $a>0$ small so that each integral is strictly below the required floor throughout $(-a,0)$, then take $\psi$ nonzero. For all sufficiently small positive times the weighted average violates the floor. Coarea rules out the proposed simultaneous surface averages too. Using a different smooth defining function with nonzero gradient introduces a bounded positive area weight and the same half-density limit.

This obstruction requires neither a sheet trace nor uniformity in $L$ of the early time. It allows all the integrated bounds above and the essential profile bounds on buffered regions. An enlarged empty collar included in an everywhere-positive profile requirement would fail already at launch. None of these observations decides stability, magnetic feedback or material cooling.
