# Maxwell feedback from the two released pressure sheets

Alternative method in [N-474](circular-momentum-tail.md).

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-471` |
| Title | Maxwell feedback from the two released pressure sheets |
| Kind | proof |
| Addresses | `G-2`, `G-7`, `G-8`, `Q-26`, `Q-28`, `Q-43` |
| Depends on | [N-465](circular-buffered-core.md), [N-466](circular-planar-continuation.md), [N-467](circular-reacting-coil.md), [N-468](circular-spatial-performance.md), [N-469](circular-retained-helium.md), [N-470](circular-fixed-wall-performance.md) |
| Dependency requirement | Compact launch and gain windows with a subluminal dispersion, pointwise charge balance, angular diffusion and a distant wall |
| Produces | A momentum bound uniform in large dilations, exact Maxwell and kinetic energy accounting, and a ten-second application at the original launch pressures |
| Difficulty | Research. Transverse averaging of retarded fields at a discontinuity with singular momentum diffusion |
| Status | Partial Lean proof. The physical inverse-cube case now has full-duration transport by N-474. The additional angular laws and hybrid operating transfer have separate hypotheses. |
| Lean evidence | [`MaxwellGroup.coil_initial`](../../PlasmaLean/Design/CircularMovingGraphMaxwellSmoothSolenoidal.lean) gives the stepped initial data. [`Safe.coupled`](../../PlasmaLean/Design/CircularMovingGraphRelMildEvolution.lean) proves positive smoothed evolution, spatial support and (M3). [`Evolution.gauss`](../../PlasmaLean/Design/CircularMovingGraphRelMildGauss.lean) uses local charge balance and neutral launch. [`Evolution.fuel`](../../PlasmaLean/Design/CircularMovingGraphRelMildFuel.lean) gives a separate fuel ceiling. [`WaveZone.response`](../../PlasmaLean/Design/CircularMovingGraphWaveZoneResponse.lean) supplies the cone inequality given local source bounds. [Finite propagation with integrable forcing](../../PlasmaLean/Design/CircularMovingGraphMaxwellGroupForcedCone.lean), [constraint propagation](../../PlasmaLean/Design/CircularMovingGraphMaxwellGroupDivergence.lean), [compactness for localized jumps](../../PlasmaLean/Design/CircularMovingGraphVelocityAverageWeak.lean), [planar comparison](../../PlasmaLean/Design/CircularMovingGraphConePhase.lean), [cone windows](../../PlasmaLean/Design/CircularMovingGraphLateralWindow.lean) and [momentum continuation](../../PlasmaLean/Design/CircularMovingGraphDriven.lean). [Full pulse](../../PlasmaLean/Design/CircularMovingGraphRelRetardedCompleteCoil.lean) and [energy laws](../../PlasmaLean/Design/CircularMovingGraphRelRetardedCompleteCubic.lean) use the alternative of N-474. |
| Audit evidence | Independent scrutiny identified the need for a smooth approximation of the angular coefficient, a common weighted variation bound and an estimate on the lateral flux of each backward cone. These points enter §§3, 5 and 8. |
| Last updated | 2026-12-28. Lean evidence and alternative method |
| Alternatives | [N-474](circular-momentum-tail.md) |

## Purpose

The radial fuel and electron distributions have zero current at launch. The current sheets of the ideal equilibrium therefore require a separate decision in a kinetic experiment. We release them, maintain only the thick winding current, and solve for both evolving fields. During a fixed pulse the region affected by the two waves has the order of the surface area. Even in that region the energy and particle currents must be defined. This is why the proof controls the whole momentum distribution.

## 1. Statement

Take any one sufficiently thin winding of [N-470](circular-fixed-wall-performance.md) and let $L$ multiply every length, including both wall and coil clearance. Keep the physical magnetic values and pressures at corresponding points. At launch set $E=0$, $B=X_L$, the actual stepped field. Maintain the compact thick-coil current $J_c$ and its field $H_L$. Release both sheet currents at time zero. The neutral radial populations supply zero current at launch and the stipulated pressure on each side. The plasma test uses the same preassigned wall, with its normal flux frozen. We solve a whole-space Cauchy problem and verify that the wall remains undisturbed.

Here are the distributional data. For $G=1/(4\pi|x|)$, $H_L=\operatorname{curl}(\mu G*J_c)$, with $\operatorname{div}J_c=0$. The [winding hypotheses](../../PlasmaLean/Design/CircularCartesianPressure.lean) give bounded current and compact support. The potential is divergence-free and its negative Laplacian is $\mu J_c$. Thus $\operatorname{curl}H_L=\mu J_c$ globally. The field is bounded, smooth in the coil-free region and $O_L(|x|^{-2})$ at infinity. Inside the outer face $b_0=X_L-H_L$ is piecewise bounded. In the exterior it equals the [finite-energy harmonic correction](../../PlasmaLean/Design/CircularMovingTraceBalance.lean). It is solenoidal, in $L^2$ and uniformly bounded by scaling, harmonicity away from the faces and the bounded traces. With normals pointing from the minus to the plus side, integration by parts gives
$$
 \operatorname{curl}b_0=\sum_{\Gamma}
      \big(n_\Gamma\times(X_L^+-X_L^-)\big)\,dS_\Gamma .
$$
There is no divergence defect, since both traces are tangent. This initial sheet current times $\mu$ is a distributional curl, so removing it leaves charge continuity intact. Ampère's equation determines an initial time derivative of $E$ which may be a measure. No instantaneous jump of $E$ is imposed. After launch the sources are the maintained winding and the evolving charged particles. The ideal stability assertion remains a test of the initial equilibrium.

In units with light speed one take either $K=\sqrt{m^2+r^2}-m$ or the following effective (hybrid) dispersion, with $r=|p|$ and mass $m$. For $a=0.8$ set $K=r^2/(2m)$ through $r=ma$. For $r>ma$ put $u=(r-ma)/(m(1-a))$ and
$$
 K=\frac{ma^2}2+a(r-ma)+m(1-a)^2(\sqrt{1+u^2}-1).
$$
Here $K'=a+(1-a)u/\sqrt{1+u^2}$ and $K''=m^{-1}(1+u^2)^{-3/2}$. The velocity and its first two derivatives match at the join. The hybrid law is classical on the launch, gain and intrinsic reaction windows of N-469. For example the 120 keV electron cutoff has classical speed below $0.69$. Its tail is an effective model. For the exact relativistic choice the continuation assertion requires compatible launches and sources. Recalibration is essential since $p\cdot V=2K-K^2/(K+m)$ at relativistic velocity $V$, so a radial distribution with the old mean kinetic energy would give a smaller pressure.

Charged species have momentum $p$, radius $r=|p|$, energy $K_s(p)$ and velocity $V_s=\nabla K_s$. Work in units with light speed one, Maxwell energy $(|E|^2+|B|^2)/2$ and mutually consistent charges in current and force. For general vacuum units a constant change of time, field and energy units gives the same inequalities. In particular $|V_s|<1$ at every finite momentum. On each compact momentum ball $V_s$ is $C^2$ with positive definite derivative. We use $V_s=O(r)$ at zero and
$$
 \frac{|V_s(p)|}{\sqrt{1-|V_s(p)|^2}}\le C(1+K_s(p)).
 \tag{M1}
$$
Both listed dispersions satisfy this. For the hybrid tail, $1-|V|$ is comparable to $(1+r)^{-2}$ and $1+K$ to $1+r$. For the dilation commutation below the scalar $\alpha=rK''/K'$ extends regularly to zero with value one. The displayed dispersions have bounded $\alpha$ and $\alpha'$.

The charged kinetic equation and the Maxwell equations away from the static coils are
$$
 \begin{aligned}
 (\partial_t+V_s\cdot\nabla_x+
  q_s(E+V_s\times B)\cdot\nabla_p) f_s
  &=Q_s(t,f)+\nu_s(r)\Delta_\omega f_s,\\
 E_t&=\operatorname{curl} B-J,\qquad B_t=-\operatorname{curl} E,\\
 \operatorname{div} E&=\rho,\qquad \operatorname{div} B=0,\qquad
 (\rho,J)=\sum_s q_s\int(1,V_s)f_s\,dp .
 \end{aligned} \tag{M2}
$$
The angular diffusion is the entire scattering term. For each charged species impose
$$
 c_0 r^{-2}\le \nu_s(r)\le C r^{-3},\qquad
 |r\nu_s'(r)|+|r^2\nu_s''(r)|\le C\nu_s(r)
$$
near zero, as in [N-466, (A1)](circular-planar-continuation.md). The fixed coefficients are functions of $r$, are positive and $C^2$ off zero, and may be inverse-cube on their entire domain. They can also be the specified angular laws evaluated at the physical speed $|V_s|$. Only the first two derivative bounds near zero and positive compact-band bounds are used. Neutrons are ballistic, with compact subluminal gains. They have no effect on the charged equations.

Take the local laws of [N-465 §2](circular-buffered-core.md) with the [N-469](circular-retained-helium.md) retained-helium choice or the original [N-462](circular-isobaric-burn.md) choice. In the hybrid case change the incident and product variables by $p=mv$ and transform the densities by $f_p(p)=m^{-3} f_v(p/m)$ within the classical windows. Apply each species change of units also to its losses and product gains. Restore physical number units in both field equations and every observation. In N-469 fast helium transfers at $4\int\chi f_F$, the total kinetic energy of the transferring population goes to slow helium and electrons, and auxiliary heating, exhaust and direct fast extraction all vanish. The cooling law is (R1) there. Use the same common activation on the whole source and its ledger. Use actual $K$ in energy tests and in the controller. Keep the given activated safeties. As initial bookkeeping one can use a fixed outer controller window through all intrinsic supports. It can also be removed as shown below. We use the following properties.

* Launch, fixed gain profiles, accepted incoming reaction and product windows, and the fast transfer window are contained in a fixed ball of radius $P_0$. Use $P_0$ strictly larger than all these radii. The radial homogeneous states $F_i(t,p)$ have compact support in that ball, are neutral with zero current, and have bounded momentum derivatives through order two with bounded first momentum derivative of their time derivative. For the calibrated hybrid laws these follow from the smooth compact inputs, the fuel integrating factors and the smooth inverse center-variable formula for the births in N-465. The scalar minimum need only be Lipschitz. The time-dependent schedules are Lipschitz.
* The charged number source is nonpositive, charge is conserved, the phase box is bounded on every fixed time interval independently of the outer controller window and there is a uniform bound on the **positive** kinetic source power per unit volume. For the last assertion discard all losses. The intrinsic gains have bounded densities and fixed compact supports by the fuel bound, the inverse product Jacobian, activation and the bounded scalar schedules. The upper bound does not require a bound on the actual kinetic energy of exhausted ash.
* On each fixed momentum ball the source is Lipschitz in $L^1,L^\infty,L^2$ on the phase box and tested product moments pass under local weak convergence on that ball. It admits the signed, bounded smooth approximations in §5. The derivative estimates there concern the actual N-465 and N-469 formulas.

**Claim.** Given any finite $S$ with these laws and bounds on $[0,S]$, for all sufficiently large $L$ there is a weak solution through $S$ of (M2) with a momentum envelope bounded independently of $L$, and with bounded fields there. The statement concerns existence by the approximations below. It does not assert uniqueness of arbitrary weak solutions. The angular law, current and fields are unsmoothed in the limit. The full number, kinetic and Maxwell energy equations are exact, globally and locally, and the signed rates of all compact-on-support smooth momentum moments exist at every fixed sharp control cut as in N-468. There is exact agreement with the homogeneous plasma and the initial field wherever the distance to both interfaces is greater than $t$. The material wall and coils see no disturbance through $S$ for large $L$.

The two fuel species, electron, fast and slow helium have a common pair of fields. In particular Gauss' law observes the full charge. The transport test concerns a solution starting at the balanced field. The field can depart from the initial geometry during the pulse.

The hybrid version preserves the **classical windows** and the exact N-467 launch pressures. It modifies the high-velocity dispersion. Section 11 gives two choices for measuring thermal energy and explains the N-469 transfer. This is a fixed-time large-device result. It gives no practical bound on the necessary size, no dynamical equilibrium after release, no stability under arbitrary perturbations and no plant construction.

The key is to identify the limit about a translated pressure interface **before** estimating a supremum of the driven field. In the limiting comparison take a weighted integral over the two directions parallel to the interface, and a supremum over the normal coordinate. The cone kernels then have exactly one logarithmic loss. A second, low-momentum weight treats the inverse-cube angular term without putting a second logarithm on the same term.

## 2. Approximations stopped in momentum

Subtract $H_L$ in Maxwell's equation and solve for $E,b=B-H_L$ by the free Maxwell group with source $(-S_h J,0)$. Here $S_h$ acts in space only. Use $S_h E,S_h b$ and $S_h H_L$ in the force. The initial data are unsmoothed. The compactly supported even kernels are nonnegative of mass one, with radius $h\downarrow0$. The six angular rotations have angle $\min(1,\sqrt{6\delta\nu_s(r)})$ and generator $\delta^{-1}(P-I)$, with $\delta\downarrow0$. This preserves number and energy at each radius. Axes may subsequently be rotated with the coordinates. The limit on compact annuli is always $\nu\Delta_\omega$, uniformly for smooth tests. The estimate near zero on a test with bounded first two derivatives is $C\nu(r)r$.

The streaming and Lorentz drifts are divergence-free in phase space because $V$ is a gradient. Each radial rotation preserves momentum volume by spherical coordinates. Thus the approximate trajectories preserve phase volume. For each prescribed continuous $L^2$ field history their spatially smoothed fields have bounded spatial derivatives. The positive mild equation is solved by the loss shift and Picard iteration on phase boxes. Fixed gains and number bounds, together with phase maximum comparison, give continuation and the usual continuity in $L^1$ under convergence of trial fields. The Maxwell map is compact by spatial smoothing of the source, finite propagation and equicontinuity of the forced part in $L^2$. More explicitly, fix the finite device and the smoothing parameters. For trial field histories in $C([0,S];L^2)$ the smoothed force and its spatial derivatives are uniformly bounded on bounded subsets by Young's inequality. The momentum bound (M3) below controls the compact domain for the mild equation on each such set. The rotations are bounded operators on $L^1$ and $L^\infty$ for fixed $\delta$. Continuity of the transport group on $L^1$ under field perturbations follows first on continuous compact data by continuous dependence of trajectories, then by isometry and density. The integral equation and the source Lipschitz estimate give continuity of the output in $C_tL^1$. Extend coefficients outside the positive phase bounds during Picard iteration and use the gain and loss comparison above. Since no source increases charged count and all speeds are bounded by one,
$$
 \|S_h J(t)\|_{H^1}\le C\|S_h\|_{H^1}\sum_{\rm charged}\int f_s(0)\,dx\,dp ,
$$
where the norm on the right refers to the convolution kernel. The forced Maxwell image has bounded $C_t H^1$ and Lipschitz $L^2$ norms, and support in a fixed enlarged ball by finite propagation. The same initial free orbit is added for all trials. Thus the map preserves a sufficiently large closed ball and has relatively compact image there by compact spatial embedding and equicontinuity. Schauder gives the coupled approximants. The cancellation of $S_h$ in global energy and fixed $h$ imply each approximate momentum envelope is finite. The analogous construction on a periodic normal coordinate uses the periodic one-dimensional convolution, the Maxwell group on the circle and finite initial mass there.

Let $Q_*=\max_s |q_s|$ in the chosen units. The bound
$$
 P_0+Q_*\int_0^t\|S_h E(u)\|_\infty\,du
 \tag{M3}
$$
is valid on the occupied support, since magnetic and angular evolution preserve radius and all gains are in the stated ball. For a fixed $P>P_0$ stop when (M3) first reaches $P$, or at $S$. Up to the stop all velocities have modulus at most $v_P<1$ and the phase and number densities per unit spatial volume are bounded by constants depending only on the cap and the law. The convolution in Maxwell is for the charge as well as the current, by charge continuity and the neutral launch. In particular the Maxwell constraint holds at the approximation level with this smoothed charge.

Here and below, local convergence on a variable stopped interval first means convergence on each compact subinterval strictly before the limiting stop. Endpoints can be obtained separately when needed. On fixed caps the following compactness facts hold in translated coordinates, as well as on the normal circle.

1. Bounded local fields, the phase box and the transport equation give local weak-star phase compactness, narrow continuity of compact tests up to the initial time and the correct initial trace. The bound on angular tests at zero is integrable. Testing the approximate kinetic square gives local bounds on the nonnegative angular jump dissipation by integration on compact spatial regions with smooth cutoffs. On fixed momentum annuli the limit has angular derivatives in $L^2_{\rm loc}$. To see this, the squared jumps divided by $\delta$ bound the directional difference quotients for each of the three rotation axes since $\nu$ is bounded below on the annulus. Testing against smooth functions and changing variables by the inverse rotations identifies their weak limits there. Only the planar solution will require this angular regularity.
2. Compact momentum averages converge strongly in local $L^2_{t,x}$ after a subsequence. Localize in space-time and to an annulus. The force is one momentum divergence of a bounded function and the six rotations are uniformly bounded as maps from the phase box into $L^2_{t,x}H^{-2}_p$ locally by Taylor integration along rotations. In the Fourier splitting with symbol $\tau+k\cdot V(p)$ the slab $|\tau+k\cdot V|\le\eta|(\tau,k)|$ has volume $O_P(\eta)$ on a fixed ball. Use the positive Hessian for the change of variables to $V$. The squared high-frequency tail above $M$ of a smooth moment is bounded by $C_P(\eta+\eta^{-6}M^{-2})$ as in N-465. This applies also to $\tau+k V_3$. Restore the small ball using the phase bound. The determining-family and product-kernel argument passes all collision controls, losses and tested product births. All currents and charges converge strongly locally in $L^2$ at the fixed cap.
3. On a compact space-time region of interest the initial translated fields converge strongly in local $L^2$, and the forced terms $S_h J$ converge strongly there by the preceding point on larger regions. The linear Maxwell energy estimate on backward enlargements gives local strong $C_tL^2_x$ field convergence. It suffices to cut the initial and source differences off on a larger backward domain and use the whole-space group. In the actual dilation no coil source remains near a translated interface. In coordinates far from plasma one can use $b$ in place of $B$. The smoothed fields converge strongly as well, by the local convergence and continuity of spatial translations of the limit.

The required bounded-field estimates at a fixed cap are proved below. For the cone comparison, in any open homogeneous region take the weak limits of $\sum_s\int|f_{s,j}-F_{si}|^2dp$ and its flux. By the flight square inequality they satisfy $\partial_t d+\operatorname{div}p_d\le C_P(d+|E|^2)$ with zero initial term and $|p_d|\le v_P d$. Indeed the angular terms dissipate, the compact reaction differences are $L^2$ Lipschitz and the residual is $-q S_h E\cdot\nabla_p F_i$. The field convergence just proved is enough to pass to the limit. Relative field energy about the local initial vacuum field has source $-E\cdot J$, with $|J|^2\le C_P d$. It has flux bounded by its density. Both densities therefore vanish in every backward light cone missing an initial sheet, by testing the sum against smooth increasing approximations to $1_{\{T-s-|x-y|>0\}}$ and an exponential factor $e^{-Cs}$ absorbing the source. The differentiated cutoff term is nonpositive since the flux is bounded by the density. Smooth distances from above with slope at most one and take a countable exhaustion by strict cones. This also proves **strong** local phase convergence in untouched open regions. The assertion applies to the translated limits with flat initial data, and to the final fixed-size solutions constructed below.

## 3. A planar reference with a bound independent of the momentum stop

For the underlying cone method and estimates of field derivatives see [Michalowski and Pankavich, Lemmas 2.2 and 2.4](https://arxiv.org/pdf/1312.3666#page=4). Their diffusion differs from the angular operator here. We derive the estimates with three momentum variables, multiple species, sources and steps.

Fix any limiting pair of one-sided fields $B^\pm$, tangential to $z=0$, and the corresponding two radial states. On a normal circle of length $D>10S+10$ take these two steps at $0,D/2$, one in each direction. The bounds below may depend on $D,S$ and the uniform side bounds. In the central backward domains this reproduces the single interface. We will extend the resulting central solution by the homogeneous reference outside its waves.

For $z=x_3$ define $R_\sigma=E_\perp-\sigma e_3\times B$, $\sigma=\pm1$. On the circle,
$$
 (\partial_t+\sigma\partial_z)R_\sigma=-J_\perp,\qquad
 E_{3,t}=-J_3,\quad E_{3,z}=\rho,\quad B_3=0 .
 \tag{M4}
$$
Replace the right sides by their one-dimensional spatial convolutions at the approximation level. At each fixed cap these equations give uniform bounded fields. Moreover the **driven parts** are uniformly Lipschitz, with a constant allowed to depend on $P$. For the transverse components use
$$
 \partial_z f=
 \frac{(\partial_t+\sigma\partial_z)f-
       (\partial_t+V_3\partial_z)f}{\sigma-V_3}.
$$
Differentiate the integrated current along the null line in (M4), with multiplier $q V_\perp/(\sigma-V_3)$ on the compact support. Integrate the first derivative in time along that line and integrate the electromagnetic divergence in momentum in the second term. The endpoint terms and force integrals are uniformly bounded, and the angular test bound at zero is $O(\nu r)$. The reaction term is bounded as well. This is an identity of distributions followed by one-dimensional spatial convolution. It proves the $z$ derivative bound independently of the smoothing length. Equation (M4) gives the time derivative. The normal component already satisfies both bounds. Thus each driven field has a uniformly converging subsequence through any fixed cap on compact prior time intervals. The free step waves are explicit.

Here is the bound for the **limit** independent of that cap. At the compact stop the weak limit has the exact positive local energy law by compactifying the kinetic tests beyond support and the linear Maxwell equation with bounded current. Add the charged number to this density. In the chosen units put
$$
 \mathcal U=\tfrac12(|E|^2+|B|^2)+\sum_s\int(1+K_s)f_s\,dp,\qquad
 \mathcal F=(E\times B)_3+\sum_s\int V_{s3}(1+K_s) f_s\,dp
$$
with the sum here over charged species. Then $|\mathcal F|\le\mathcal U$ and
$\partial_t\mathcal U+\partial_z\mathcal F\le C_S$
by the uniform upper source bound. For either sign,
$$
 |J_\perp|\le C(\mathcal U-\sigma\mathcal F).
 \tag{M5}
$$
Indeed $\sup_{|w|=v}|w_\perp|/(1-\sigma w_3)=v/\sqrt{1-v^2}$, and (M1) applies. To integrate the null triangle without any trace convention, fix a nonnegative smooth compact function $\psi$ on the lifted line and use
$$
 \phi(s,x)=\int_{x-(t-s)}^{x+(t-s)}\psi(y)\,dy,\quad 0\le s\le t.
$$
The two terms of $-\mathcal U\phi_s-\mathcal F\phi_x$ are the **positive** fluxes $(\mathcal U-\sigma\mathcal F)\psi(x+\sigma(t-s))$, summed over $\sigma$. Approximate the terminal cutoff using $\phi(t,\cdot)=0$. The integrated sum is at most $(2t\|\mathcal U(0)\|_\infty+C_S t^2)\int\psi$. By (M5) this bounds the absolute driven line integrals in (M4) against every such $\psi$. This proves the essential bound without restricting an arbitrary representative of $J$ to a null line. This bounds the transverse driven field uniformly even as the fixed cap is increased. The total charged count on the circle is nonincreasing. Gauss bounds the oscillation of $E_3$ by the number times a fixed constant, and its mean is controlled by integrating $-J_3$ in time. This proves
$$
 \| (E,B)_{\rm driven}\|_\infty\le C_{\rm pl}(S)
 \tag{M6}
$$
for every cap limit, with the same constant for all possible trace pairs and both interfaces. It uses only the positive gain bound, initial data bounds and fixed period.

Choose $P$ strictly greater than $P_0+Q_*S(C_{\rm pl}+C_{\rm free}+2)$ for a common bound on the free fields, taken large enough also for §4. If arbitrarily fine circle approximations attained this stop, pass to a subsequence of hitting times $\tau_j\to\tau$. At a fixed cap the uniform field bound excludes $\tau=0$. On each compact interval before $\tau$ the driven fields converge uniformly by the Lipschitz bound and satisfy (M6) in the limit. The free fields are uniformly bounded before and after spatial convolution. The omitted last time interval has arbitrarily small contribution to (M3) by the fixed-cap bound. This contradicts the stop definition. We obtain a compactly supported reference through $S$ on the circle. The cone argument of §2 gives exact agreement with the relevant radial cell solution outside the two wedges. On the line keep the solution near zero and extend by the corresponding untouched profiles and fields on both sides, making the joins in open homogeneous neighborhoods. Denote this reference by $F_s(t,z,p), E^P(t,z), B^P(t,z)$. It solves the one-jump Cauchy problem. Its driven fields are Lipschitz, uniformly for each fixed cap.

## 4. Retarded fields at a fixed three-dimensional momentum cap

These are localized versions of the light-cone formulas used in the Glassey–Strauss method. See [Luk and Strain, §§2–3](https://arxiv.org/pdf/1406.0165) for the collisionless background. I include the reduction because the angular term and the nonsmooth free data matter here. We use no general theorem on classical three-dimensional data.

First control the free wave $E^{\rm fr}, b^{\rm fr}$ launched by $(0,b_0)$, $b_0=X_L-H_L$. The distributional curl is a bounded trace times surface area measure on the two sheets and the divergence vanishes. In wave notation
$$
 E^{\rm fr}=\frac{\sin(t|D_x|)}{|D_x|}\operatorname{curl} b_0,\qquad
 b^{\rm fr}=\cos(t|D_x|)b_0 .
$$
The first wave has the unit-speed three-dimensional kernel $\delta(|x-y|-t)/(4\pi t)$. For the second differentiate $t$ times the spherical average of $b_0(x+t\omega)$, obtaining a bounded average and the same kernel acting on directional first derivatives. The regular side derivatives are uniformly bounded in sheet neighborhoods, and outside them the free solution is stationary by local uniqueness wherever the initial sheet is beyond distance $t$. The field $H_L$ is uniformly bounded. On each possible contributing sheet one has
$$
 t^{-1}\int_{\Gamma_L}\delta(|x-y|-t)\,dS_y\le C_S,\qquad 0<t\le S ,
 \tag{M7}
$$
in the sense of bounded densities. To see this use the nearest point normal chart for $x$ within distance $S$ and $L$ large. In tangent polar coordinates $y=y_0+\rho\eta+g(\rho\eta)n$, with $g=O_S(\rho^2/L)$ and $\nabla g=O_S(\rho/L)$. The derivative of $|x-y|^2$ in $\rho$ is $2\rho+O_S(\rho/L)$, so pushing the surface element $O(\rho)d\rho\,d\eta$ to squared distance gives a bounded density, including near zero. The scaled tubular radius and compact embedded surface exclude other patches in this fixed ball. This proves a common bound $C_{\rm free}$, including any convolution by a probability kernel. Near a translated interface the free field converges in local space-time $L^2$ to the free plane waves, by local energy or by the translated initial data.

Write the driven field in three dimensions with zero initial data as $\mathcal W(f)$. It has charge $\rho$ and current $J$. For the regularizations the driven field is $S_h\mathcal W(f_j)$ by linearity. The kinetic force includes another convolution. The launch is neutral and has zero kinetic current, so the forced waves have zero position and velocity data at $0$. Their component equations are
$$
 \Box E^{\rm dr}=-\nabla\rho-\partial_t J,\qquad
 \Box B^{\rm dr}=\operatorname{curl}J .
$$
For any component write the corresponding integrand as a sum of $(a(p)\partial_s+b(p)\cdot\nabla_y)f$ including the charges. Let $R=|y-x|,\ \omega=(y-x)/R,\ s=t-R$ and
$$
 T_i=\partial_{y_i}-\omega_i\partial_s,\qquad
 A=\frac{a+b\cdot\omega}{1+V\cdot\omega},\qquad D=b-AV .
$$
Then
$$
 a\partial_s+b\cdot\nabla_y=A(\partial_s+V\cdot\nabla_y)+D\cdot T .
$$
The denominator is at least $1-v_P>0$. In the wave integral integrate the tangential term by parts in $y$. The boundary term is the initial-data integral on $R=t$ with multiplier $D\cdot\omega/(4\pi t)$. At zero radius the area eliminates the boundary contribution. Differentiating $D/(4\pi R)$ costs $C_P/R^2$. In the first term substitute the kinetic equation and integrate its force divergence by parts in momentum. The angular contribution on the test $A$ costs at most $C_P(1+r^{-2})$ because $\nu\le C r^{-3}$ at small $r$ and two rotation derivatives cost $O(r)$. The same bound holds for the six rotations. The other $R^{-1}$ contributions have bounded multipliers multiplying the compact reaction or the phase density times the fields. All identities are valid as space-time distributions by the retarded fundamental solution. Equivalently smooth in space first and use temporal integration by parts on the smoothed weak equations. Integrating also over the cone vertices on compact sets gives absolute integrability by Fubini. The displayed integrals are thus formulas at almost every vertex, with smooth-test identities before choosing representatives.

For the approximants at a cap the phase box and bounded support therefore imply
$$
 \|\mathcal W(f_j)(t)\|_\infty\le C_{P,S}
 +C_{P,S}\int_0^t(t-s)\|(\widetilde E_j,\widetilde B_j)(s)\|_\infty\,ds ,
 \tag{M8}
$$
where tildes denote the actual smoothed force fields. The $R^{-2}$ bound integrates to a constant times $t$ and $r^{-2}$ is momentum-integrable. For fixed regularization the smoothed fields are bounded in advance by the finite energy. The bounded free term and Gronwall in (M8) give a bound independent of the smoothing and of large $L$. This proves the fixed-cap boundedness used in §2 and excludes a zero limiting stop. The same argument for a difference with identical initial data has no initial sphere term. We will exploit the separate powers $R^{-2},R^{-1}$ in that formula.

## 5. Planar momentum variation, including a logarithmically weighted version

The estimate needed below is, with $w_\epsilon=(\epsilon^2+r^2)^{-1}$ and $\ell_\epsilon=1+\log(1/\epsilon)$,
$$
 \sum_s\int_{|z|<2S+1}\int w_\epsilon(p)\,|D_p F_s(t,z)|(dp)\,dz
 \le C \ell_\epsilon(1+a(t)),\qquad a\in L^2(0,S).
 \tag{M9}
$$
The same bound without $w_\epsilon$ holds with no logarithm. One common $a$ works for all dyadic $0<\epsilon\le1$. The notation denotes bounded variation in momentum disintegrated over $t,z$. The integration width can be enlarged in the homogeneous extension. I prove this for both interfaces on the circle. Only the charged species are needed.

### 5.1. Removing the two free-wave jumps in a linear comparison

In the central wedge $|z|<t$ the free fields are **constant**. Indeed $E_\perp^{\rm fr}= e_3\times(B^+-B^-)/2$, $B_\perp^{\rm fr}=(B^++B^-)/2$ there, by (M4). The same holds with reversed traces in the opposite wedge. Replace only these free waves by smooth time-independent functions of $z$ equal to those interior constants in fixed neighborhoods of the two respective wedges, interpolating in the gaps. Add back the actual Lipschitz driven parts. The resulting $E^*,B^*$ are Lipschitz on the whole cylinder. On the untouched intervals $F$ equals the corresponding smooth radial $F_i(t,p)$. Thus in these prescribed fields the actual reference solves the kinetic equation with the additional known signed term
$$
 R_s(t,z,p)=\sum_i 1_{\text{untouched interval }i}(t,z)\,
       q_s E^*(t,z)\cdot\nabla_p F_{si}(t,p).
 \tag{M10}
$$
There is no magnetic correction on radial data, and the original electric field is zero there. This identity only changes the momentum drift. There is no differentiation of the indicator by the transport on the left. The known right side, with its momentum derivative, is bounded and compactly supported. Its time derivative at each time is a spatial measure of uniformly bounded variation, uniformly on the momentum support, by the bounded moving-front speed and bounded derivatives of the radial curves. Convolution of the extended data preserves the resulting uniform integrated bound. Endpoint extensions may use constant continuation in time.

To prove (M9) use a second approximation, only for the planar comparison. Denote it by $F^\lambda$ with $\lambda\downarrow0$. Smooth the prescribed $E^*,B^*$ in time and $z$, keeping their common Lipschitz bound. Smooth (M10) in time and $z$, and the initial step only in $z$. Where needed approximate $V$ by smooth radial gradients with uniform derivative bounds on the working ball, with the same near-zero behavior and with $|\alpha|+|\alpha'|$ bounded independently of smoothing. For the hybrid law smooth through the join in a fixed small annulus with convergence of $K$ through order three, preserving a positive lower bound on $K'$ there and leaving the origin unchanged. Use the original smooth tail or a bounded smooth extension beyond the occupied ball. Take
$$
 h=(r^2+\lambda^2)^{1/2},\qquad
 \nu_\lambda(r)=\int\nu^{\rm ext}(e^\tau h)\,\vartheta_\lambda(\tau)\,d\tau,
$$
where the positive extension agrees through a ball larger than the occupied cap and is a fixed positive constant at high momenta, and $\vartheta_\lambda$ is a smooth probability density supported in $(-\lambda,\lambda)$. This is smooth even for a $C^2$ input on annuli. The two logarithmic derivative bounds and the near-zero bounds with $h$ in place of $r$ hold uniformly, by differentiation before averaging and the fixed positive high extension. Add $\lambda\Delta_p F^\lambda$ on the right. Smooth the scalar minimum and schedules in $Q$ with uniform Lipschitz bounds. In this auxiliary signed problem smoothly clip input phase values by a smooth bounded function equal to the identity on the entire actual phase box and a neighborhood of it. Extend scalar divisions and roots smoothly on the inactive sets as in N-465. Negative values of the auxiliary profiles cause no difficulty. The resulting $Q_\lambda$ is bounded on all inputs, has fixed compact output and dependence windows, and is $L^1$ Lipschitz uniformly. At the actual $F$ it converges to the actual $Q(F)$.

For fixed smoothing this is a smooth semilinear equation. The linear backward diffusion uses rotational noise $\sqrt{2\nu_\lambda}\mathcal R_i$ with its Itô drift $-2\nu_\lambda p$, additive noise $\sqrt{2\lambda}$ and the reversed prescribed drifts. The coefficients at fixed regularization have bounded positive-order derivatives with at most linear growth of the fields in momentum. Picard with the bounded Lipschitz source gives the solution. The differentiated flow equations give smoothness by the same finite-order Gronwall argument as N-466 §2.2, with bounded Lorentz drift and constant high extension here. Equivalently Picard in each successive derivative norm works since the highest derivative of the clipped smooth source enters linearly with bounded coefficients at fixed smoothing. Smooth momentum approximations to the known $R$ and profiles can be used first. The radial stochastic displacement of $\langle p\rangle$ has bounded drift and bounded quadratic variation on the fixed interval by tangency, since $|E^*|$ is bounded. Its exponential tail and the fixed-regularization derivative estimates give polynomial integrability for the integrations by parts below. The phase suprema are uniform by contraction and the bounded compact sources. No positivity is needed for $F^\lambda$.

### 5.2. Taking the auxiliary approximation back to the actual planar solution

The clipping in this argument is useful only if the approximations converge to $F$. This can be proved in $L^1$ without passing a nonlinear pointwise clip by weak convergence. Here are the commutator details used again later. The original fixed-cap solution has angular gradients in local $L^2$ on compact annuli by §2. Convolve it in $z,p$, with a radial momentum mollifier, obtaining $F^\eta$. On every smaller annulus,
$$
 L^* F^\eta-(Q(F)+R)^\eta\longrightarrow0\quad\text{in local }L^1 ,
 \tag{M11}
$$
where $L^*$ is the transport in the prescribed Lipschitz fields minus the original angular diffusion. For a first-order divergence-free Lipschitz drift the commutator has a uniform local $L^1$ operator bound by the segment formula for the coefficient difference, and vanishes on smooth inputs, hence on $L^1$ inputs by density. For the angular term rotations commute with the radial convolution. The error is a sum of
$$
 \mathcal R_i\big((\nu g)^\eta-\nu g^\eta\big),\qquad
 g=\mathcal R_i F .
$$
Radial $\nu$ has bounded first derivative on the annulus. Differentiating the kernel in the rotation direction gives a uniformly $L^2$-bounded operator on $g$, since the coefficient difference costs $O(\eta)$ and the kernel derivative $O(\eta^{-1})$ in $L^1$. The expression tends to zero on smooth $g$ directly, then for all $L^2$ inputs by density. This proves (M11) including the time integral. The convolved paths are absolutely continuous in time on compact annuli by their weak equations.

Subtract the equation for $F^\eta$ from the signed auxiliary equation, take an absolute-value inequality by smooth convex approximation, and integrate with a radial cutoff supported on an annulus. On fixed annuli the difference of the smoothed operators on the fixed smooth $F^\eta$ tends to zero as $\lambda\to0$, including $\lambda\Delta_p F^\eta$. The angular and additive diffusions on the difference have favorable sign apart from the ordinary additive diffusion on the cutoff. The source differences are bounded by $C\sum_s\|F^\lambda_s-F_s\|_1+o(1)$ in addition to the mollification errors. At a small inner radius $b$, cutoff differentiation costs $C b^2$ by the phase bounds and bounded fields. Outer tails are uniformly negligible by the base square estimate in §5.3 with weight $\langle p\rangle^4$. The initial difference converges to zero. Gronwall, first letting $\lambda\to0$ on a fixed annulus and then $\eta\to0$ and removing the inner and outer cutoffs, gives strong $L^1$ convergence to $F$. The actual solution has compact support, so the high extension of $\nu$ is immaterial. This argument avoids any uniqueness assertion about rough three-dimensional fields.

### 5.3. Weighted tests of the planar equation

For the estimates suppress the species index and the superscript $\lambda$, and write $e=qE^*_\lambda,\ b=qB^*_\lambda$, $\nu=\nu_\lambda$. All constants may depend on the fixed cap but are independent of $\lambda,\epsilon$. For each $0<\epsilon\le1$ take $0<\lambda\le\epsilon^4$. Set
$$
 \begin{aligned}
 L&=\partial_t+V_3\partial_z+(e+V\times b)\cdot\nabla_p
                       -\nu\Delta_\omega-\lambda\Delta_p,\qquad D=p\cdot\nabla_p,\\
 W_0&=\langle p\rangle^4,\qquad
 W_1=\langle p\rangle^4(1+(\epsilon^2+r^2)^{-3/2}),\qquad
 W_b=h^{-1}\langle p\rangle^4,\\
 u_0&=h^{-1},\qquad u_1=h^{-1}w_\epsilon,\qquad
 L_0=1,\quad L_1=\ell_\epsilon,\quad L_b=1.
 \end{aligned}
$$
In this section $\mathcal R F$ is the vector of rotational derivatives. For $j=0,1,b$,
$$
 \sup_t\int W_j F^2+\int_0^S\!\int W_j
       (\nu|\mathcal R F|^2+\lambda|\nabla_p F|^2)\le C L_j .
 \tag{M12}
$$
Here integrals with no domain indicated are over the normal circle and all momenta. Each weight has compact-ball integral at most $C L_j$, so the bounded sources and initial data cost that much. The explicit radial logarithmic derivative dotted with $e$ is a first spherical harmonic of size at most $C/h$. For such a term use $\Delta_\omega g=-2g$ and integrate by parts on the sphere against the square. The cost is a small part of angular dissipation plus $C\int W_j F^2/(h^2\nu)$, which is controlled since $h^{-2}\le C\nu$. The regularized radial laws also give $\lambda\Delta W_j\le C W_j$. For $W_1$ use $\lambda/\epsilon^2\le1$, and for $W_b$ use $\Delta h^{-1}=-3\lambda^2 h^{-5}\le0$ and the nonpositive mixed term against the increasing fourth-power weight. This proves (M12).

Define $P_i=p_i/h^2$ and write
$$
 \nabla_p F=P\,DF+g+d,\qquad
 |g|\le C h^{-1}|\mathcal R F|,\qquad d=\lambda^2 h^{-2}\nabla_p F .
 \tag{M13}
$$
This is the radial and angular decomposition with the regularized denominator. In particular, with $\varphi_0=1,\varphi_1=w_\epsilon$,
$$
 \int \varphi_j|\nabla_p F|
 \le C\int u_j|DF|+ C\sqrt{L_j}\,a_\lambda(t)+C\epsilon^{-2}\sqrt{\lambda}\,b_\lambda(t)
 \quad (j=0,1),
 \tag{M14}
$$
where in the $j=0$ estimate the $\epsilon^{-2}$ factor is omitted. The functions $a_\lambda,b_\lambda$ are the square roots of the summed $W_b$ angular and additive dissipations at time $t$ and have uniform $L_t^2$ bounds. Indeed
$$
 \int_{\mathbb R^3}\frac{\varphi_j^2}{h^2 W_b\nu}\,dp\le C L_j
$$
because at low $r$ the integrand before the volume element is at most $C\varphi_j^2 h$. For $d$ we use the stronger estimate
$$
 \int h^{-1}|d|\le
 C\lambda^{3/2}\left(\int_{\mathbb R^3} h^{-5}\langle p\rangle^{-4}dp\right)^{1/2}
 b_\lambda(t)\le C\sqrt\lambda\,b_\lambda(t).
 \tag{M15}
$$
For the unweighted integral of $|d|$ in (M14), use this inequality at $r<1$ and the direct, smaller large-radius estimate from the $W_b$ dissipation at $r\ge1$.

### 5.4. Derivative system

Set $Y=(DF,F_t)^{\mathsf T}$, $U=Q_\lambda(F)+R_\lambda$. Let $J_\alpha$ have only entry $(1,2)=\alpha$ and let $M_i$ have first column $((1+\alpha)e_i,-\partial_t e_i)^{\mathsf T}$ and second column zero. Direct commutation yields
$$
 \begin{aligned}
 L Y &= (J_\alpha+\textstyle\sum_i P_i M_i)Y+S_2+S_1,\\
 S_2 &=
 \binom{(V\times b)\cdot\nabla_p F+(D\nu-\alpha\nu)\Delta_\omega F
                       -(2+\alpha)\lambda\Delta_p F}
       {-(V\times b_t)\cdot\nabla_p F}
 +\binom{(1+\alpha)e\cdot g}{-e_t\cdot g},\\
 S_1 &=\binom{(D-\alpha)U}{U_t}
            +\binom{(1+\alpha)e\cdot d}{-e_t\cdot d}.
 \end{aligned}
 \tag{M16}
$$
Indeed $D V=\alpha V$. Eliminate $-\alpha V_3\partial_z F$ from $[L,D]F$ by $LF=U$. The remaining magnetic coefficient becomes $V\times b$. Its time derivative in the second row involves only the smoothed Lipschitz fields. The use of (M10) avoids a derivative of the wave-front step fields here.

Write $Y=X+Z$, where $X$ has zero data and source $S_2$ in the coupled linear system, and $Z$ has data $Y(0)$ and source $S_1$. For $j=0,1$ square testing $X$ with $W_j$ gives
$$
 \sup_t\int W_j |X|^2\le C L_j,\qquad
 \sup_t\int u_j |X|\le C L_j .
 \tag{M17}
$$
Here are the estimates. Each singular matrix entry is again a first spherical harmonic bounded by $C/h$. The same angular integration as in (M12) absorbs it. The bound $|D\nu-\alpha\nu|\le C\nu$ permits angular integration by parts in the diffusion of $F$ followed by (M12). The ordinary Laplacian term is integrated by parts once. In addition to (M12) and the additive dissipation of $X$, use $\lambda|\nabla\log W_j|^2\le C$ and bounded $\nabla\alpha$. The two magnetic terms are bounded by $C|\mathcal R F|$ and $|g|\le C h^{-1}|\mathcal R F|$. This uses that $V$ is radial and $|V|/r$ bounded. Apply (M12) and $h^{-2}\le C\nu$ with the constant high extension. Gronwall proves the first inequality. Cauchy–Schwarz gives the second since $\int u_j^2/W_j\,dp\le C L_j$. For $j=1$ and $\epsilon<r<1$ the last radial integral is logarithmic. For $r<\epsilon$ it is uniformly bounded.

The source estimate, summed over species, is
$$
 \begin{aligned}
 \int u_j |S_1(t)| \le{}&
 C\int u_j |Y(t)|
 +C L_j\left(1+\int u_0|Y(t)|+a_\lambda(t)+b_\lambda(t)\right)
 \qquad (j=0,1).
 \end{aligned}\tag{M18}
$$
To check this, the known term (M10) has the stated bounded-integral derivative estimate and the compact-ball integral of $u_j$ is at most $C L_j$. Formula (M15) bounds the $d$ remainder since $\epsilon^{-2}\sqrt\lambda\le1$. For the kinetics, where a loss differentiates the phase value itself it gives a bounded coefficient times $DF$ or $F_t$, with the same assertion for the smooth input clip. Derivatives of bounded scalar rates use bounded derivatives of the time schedules and compact moments of $F_t$, controlled by $\int u_0|Y|$ on the windows. Their fixed shapes and multipliers in the output velocity cost at most $C L_j$. Fuel loss kernels and their explicit momentum derivatives are bounded with compact support. For a product birth use the inverse center variable of N-465 §2, with bounded derivatives and Jacobian on the support. A momentum derivative of the output integral costs the sum of the ordinary compact $L^1$ norms of the incident first derivatives plus a constant, by the bounded opposite phase value and the change of variables back. Use (M14) for $j=0$. A time derivative uses the corresponding $F_t$ norms. The charged product window is separated from momentum zero, so these estimates with $u_j$ on this output have bounded weights. The other gains use fixed smooth profiles. This proves (M18). This is where the actual compact law and its specified radial profiles enter.

### 5.5. The weighted first-power estimate

For $j=0,1$ write $\nabla_p\log u_j=-\gamma_j P$, with $\gamma_0=1,\ \gamma_1=1+2h^2/(\epsilon^2+r^2)$. The $\gamma_j$ are bounded and their first two momentum derivatives cost at most $C h^{-k}$ at order $k$. Put
$$
 A_i=\operatorname{sym}M_i-\gamma_j e_i I,\qquad
 C_i(t,z,r)=\int_t^S e^{-2\nu(r)(s-t)} A_i(s,z,r)\,ds,\qquad
 D_0=\chi(r)\sum_i P_i C_i .
$$
Here $\chi$ is one near zero and supported in a fixed small ball. Then $C_{i,t}-2\nu C_i=-A_i$,
$$
 |C_i|\le C/\nu,\quad |\nabla_p^k C_i|\le C/(h^k\nu)\ (k=1,2),\qquad
 |\partial_z C_i|\le C
$$
near zero. Differentiate the exponential and use the first two rate bounds. For the spatial derivative of the $\partial_t e$ contribution, first integrate by parts in $s$ as in (A12)–(A13) of N-466. Only bounded $\partial_z e$, the two endpoint terms and the unit-mass exponential derivative kernel occur. In particular no common bound on a mixed derivative of the smoothed fields is needed.

Choose the radius and then $\lambda$ small enough for $\|D_0\|\le1/10$, since $(h\nu)^{-1}\le C h$ near zero. For $y\ne0$ use
$$
 \Phi(t,z,p,y)=u_j\left(|y|+\frac{y^{\mathsf T}D_0 y}{|y|}\right).
$$
This convex function of $y$ lies between $0.9u_j|y|$ and $1.1u_j|y|$. Its transverse Hessian after division by $u_j$ is at least $(1-3\|D_0\|)/|y|$ and its radial Hessian component is zero. With $L^+$ having the **positive** diffusion signs and acting on explicit variables only,
$$
 L^+\Phi+\nabla_y\Phi\cdot(J_\alpha+\textstyle\sum P_i M_i)y
 \le C u_j |y| .
 \tag{M19}
$$
The leading singular term from $u_j|y|$ is $u_j\sum P_i y^{\mathsf T} A_i y/|y|$. It is canceled where $\chi=1$ by $(\partial_t+\nu\Delta_\omega)D_0=-\chi\sum P_i A_i$. Away from that ball the offending $P_i$ are bounded. Other terms use
$$
 |P||D_0|\le C/(h^2\nu),\quad |V_3\partial_zD_0|\le C,\quad
 |\nabla_pD_0|\le C/(h^2\nu),\quad
 |\nabla_p^2 D_0|\le C/(h^3\nu).
$$
The last bound multiplied by $\lambda$ is bounded. The mixed derivative term $\lambda|\nabla\log u_j|\,|\nabla D_0|$ is bounded as well. Finally $\lambda\Delta u_j\le C u_j$, since the $h^{-1}$ Laplacian is nonpositive and the extra relative derivative terms from $w_\epsilon$ cost at most $C\lambda/\epsilon^2$.

Integrate the convex chain rule for $\Phi(Z)$ as in (A16) of N-466. In each rotational or ordinary diffusion direction the mixed chain terms integrate to the positive explicit second derivative in (M19), leaving a nonpositive Hessian contribution. At zero one may append $\tau\langle p\rangle^{-6}$ as an extra component with zero matrix blocks, applying the same construction to the enlarged $A_i$. Its additional bounded drift-diffusion coefficient and integrated initial cost disappear as $\tau\downarrow0$ for fixed $\epsilon$. The result is
$$
 \int u_j |Z(t)|\le C\int u_j|Y(0)|+
 C\int_0^t\!\int u_j(|Z|+|S_1|).
$$
The initial integral is at most $C L_j$. The smoothed spatial launch step has uniformly bounded total variation, $V_3=O(r)$ near zero, and the initial angular diffusion vanishes by radiality. The other initial terms are smooth bounded momentum profiles. Apply (M17)–(M18) first to $j=0$ and then to $j=1$, using Gronwall in that order. We obtain
$$
 \sup_{t\le S}\int u_j|Y(t)|\le C L_j .
$$
Now apply (M14). For each fixed $\epsilon$, $\epsilon^{-2}\sqrt\lambda\,b_\lambda\to0$ in $L^2_t$. Take a common weak $L^2$ limit of $a_\lambda$ and use the strong convergence of §5.2 and lower semicontinuity of momentum variation with arbitrary nonnegative smooth time factors. A countable intersection gives (M9) with a single $a(t)$ for all dyadic weights. For clarity, these momentum derivatives have no concentration singular in the base variables $(t,z)$. The usual slicing proof is to test the momentum derivative with a countable determining family of compact smooth momentum vector fields of norm at most one, take successively finite pointwise suprema of their pairings with the phase density, and integrate in $t,z$. Approximating the optimizing measurable partitions by smooth coefficients bounds each integral by the total variation. Monotone convergence gives a finite integrated slice norm and the slice derivatives represent the distribution by Fubini. The same reasoning applies with each fixed radial weight.

## 6. Absolute-value inequalities for a translated three-dimensional limit

Take a sequence of three-dimensional approximation scales $h_j,\delta_j\downarrow0$ and $L_j\to\infty$, stopped at a common cap $P$ as above. Translate to a sheet and rotate its normal to $e_3$. By N-467 the launch fields and populations converge locally in $L^2$ to the planar step, after a subsequence. Work strictly before the limiting stop. The bounds from §§2 and 4 give a limiting solution $f,E,B$ on all compact cylinders of the line times the transverse plane. The field convergence is locally strong as in §2. Write $x=(x',z)$ with $x'\in\mathbb R^2$. Use the planar solution $F,E^P,B^P$ with exactly those limiting traces. Both agree with the untouched states when $|z|>t$. In that region the absolute discrepancy below vanishes as well by the **square** comparison in §2.

After a subsequence put
$$
 m_s=\operatorname{w^*\!-\!lim}_j |f_{s,j}-F_s|,
 \qquad d=\sum_s\int m_s\,dp,\qquad p_d=\sum_s\int V_s m_s\,dp,\qquad
 A(t,x)=|E-E^P|+|B-B^P|.
$$
Thus $m_s\ge |f_s-F_s|$, the phase box and compact support apply to $m_s$, and $|p_d|\le v_P d$. Write
$$
 H_\epsilon(t,z)=\sum_s\int w_\epsilon(p)\,|D_p F_s(t,z)|(dp),\qquad
 H(t,z)=\sum_s\int |D_p F_s(t,z)|(dp).
$$
By (M9) their integrals over $|z|\le S+1$ are bounded by $C\ell_\epsilon(1+a(t))$ and $C(1+a(t))$, respectively.

We claim the following two distributional inequalities, including zero initial contributions:
$$
 \begin{aligned}
 \partial_t d+\operatorname{div}p_d &\le C d+C A H,\\
 \partial_t d_\epsilon+\operatorname{div}p_\epsilon
  &\le C d_\epsilon+C A (H_\epsilon+\ell_\epsilon).
 \end{aligned}\tag{M20}
$$
Here $d_\epsilon$ is comparable to $\sum\int w_\epsilon m_s$, and $p_\epsilon$ is the corresponding flux with $|p_\epsilon|\le v_P d_\epsilon$. Constants are independent of dyadic $\epsilon$. We give details to avoid any renormalization assumption for the rough limiting fields.

First smooth the **planar** comparison only, as in (M11), keeping an annulus bounded away from momentum zero. The same commutator statement holds in the original plane fields on the line. Indeed replace the smoothed compensating (M10) and the drift difference by their sum
$$
 R^\eta+
 q\big(E^P-E^*+V\times(B^P-B^*)\big)\cdot\nabla_p F^\eta .
$$
This tends to zero locally in $L^1$. Off the wave fronts the terms vanish in the wedge or cancel on the exterior by (M10) and the smooth radial data there. In a shrinking strip about the fronts the bound on $\nabla_p F^\eta$ is the convolution of the actual momentum variation. Its mass over such strips tends to zero by the slice absolute continuity just proved. Smooth outside the central cell using an analogous extension on the line, or restrict to any fixed compact normal interval and use the homogeneous extension in the gaps. The initial comparison also tends to the correct step in local $L^1$.

For fixed smoothing of $F$ subtract its equation from the flight equation for $f_j$ and use the convex absolute-value inequality along the approximate flights. For the jumps this uses
$\operatorname{sign}(u)\mathcal A_{\delta_j}u\le\mathcal A_{\delta_j}|u|$,
with $u=f_j-F^\eta$. With smooth convex approximations to the absolute value the same assertion follows by Jensen. The jump difference on fixed smooth $F^\eta$ tends to the angular differential operator on compact annuli. In the field difference times $\nabla_p F^\eta$, first let $j\to\infty$ using strong field convergence. Then let $\eta\to0$. The absolute derivative is bounded by convolution of the momentum variation, and its weighted momentum integral is bounded by convolution in $z$ of $H$ or $H_\epsilon$, up to a factor tending to one for a fixed positive smooth weight. This convolution converges in local $L^1_{t,z}$. Multiplication by the bounded function $A(t,x)$ and integration on compact sets is legitimate, with the asserted upper bound. The difference between $|f_j-F^\eta|$ and $|f_j-F|$ is bounded by $|F^\eta-F|$. This justifies using the same $m_s$ throughout. In the terms differentiating the momentum test, a strongly converging bounded field times a weak-star bounded discrepancy passes by duality.

For unweighted tests the reaction difference is bounded locally after momentum integration by $C\sum_s\int |f_{s,j}-F_s|dp$. With $w_\epsilon$ the corresponding integrated weighted bound has a constant independent of $\epsilon$:
$$
 \sum_s\int w_\epsilon |Q_s(t,u)-Q_s(t,v)|\,dp
       \le C \sum_s\int w_\epsilon|u_s-v_s|\,dp .
 \tag{M21}
$$
The charged product output is separated from zero and obeys the usual $L^1$ bound. Smooth fixed profiles have uniformly bounded $w_\epsilon$ integrals. Scalar loss coefficients have bounded dependence on compact moments and act on phase-box inputs with the same weighted bound. Fuel loss kernels also have a uniformly bounded operator norm into bounded coefficient functions. The remaining multiplier of the phase difference itself is bounded. On the fixed support $w_\epsilon$ is bounded below by a positive constant. This proves (M21). For both inequalities one can initially keep an inner cutoff vanishing on $r<b$ and an outer cutoff beyond support. For fixed $\epsilon$ the inner force cost is $O_\epsilon(b^2)$ and angular differentiation of a radial cutoff vanishes. Remove it after the preceding limits. This proves the first inequality of (M20).

For the second inequality the derivative of $w_\epsilon$ against the planar electric field must not be estimated in absolute value. On the line choose the Lipschitz extension $E^*$ of the wedge field as in §5.1. With $\chi$ one in a small ball about zero and supported in a slightly larger small ball, use instead the species test
$$
 \zeta_{\epsilon,s}=w_\epsilon(1+g_{\epsilon,s}),\qquad
 g_{\epsilon,s}=
 -\chi(r)\frac{q_s\,p\cdot E^*(t,z)}
                    {\nu_s(r)(\epsilon^2+r^2)} .
 \tag{M22}
$$
The correction is $O(r)$ there, with bounded first momentum derivative and bounded time and spatial derivatives, uniformly in $\epsilon$, by (A1). Choose the ball so that $|g|\le1/4$. On the wedge
$$
 \left|(\partial_t+V\cdot\nabla_x+
 q(E^P+V\times B^P)\cdot\nabla_p+\nu\Delta_\omega)\zeta_\epsilon\right|
 \le C w_\epsilon .
 \tag{M23}
$$
Indeed $qE^P\cdot\nabla_p w_\epsilon=-2q\,w_\epsilon(p\cdot E^P)/(\epsilon^2+r^2)$ is canceled by $\nu w_\epsilon\Delta_\omega g$ near zero since $\Delta_\omega g=-2g$. The derivative of $w_\epsilon$ multiplied by $g$ costs $Cw_\epsilon$. The magnetic term on $w_\epsilon$ vanishes. This proves (M23). Outside the wedge $m_s=0$. The $E^*$ in the test is Lipschitz. One can smooth it in $t,z$ first and pass in the differentiated tests by local strong convergence of first derivatives and the phase bounds. The remaining field difference against the gradient costs
$$
 A(t,x)\int |\nabla_p\zeta_\epsilon|m_s\,dp
  \le C A(t,x)\left(1+\int_0^{P} \frac{r^3}{(\epsilon^2+r^2)^2}\,dr\right)
  \le C\ell_\epsilon A(t,x)
$$
by the phase box. Define $d_\epsilon=\sum_s\int\zeta_{\epsilon,s} m_s\,dp$ and $p_\epsilon$ by inserting $V_s$. Equations (M21)–(M23) give the second inequality of (M20).

## 7. Integrating in the two tangential coordinates

This step avoids a false uniform estimate on small pieces of a focused light cone. Put
$$
 \beta(x')=\exp(-\sqrt{1+|x'|^2}),\qquad
 A_*(t)=\operatorname*{ess\,sup}_z\int_{\mathbb R^2}
                        \beta(x') A(t,x',z)\,dx',\qquad
 Y(t)=\int_0^t (1+a(s))A_*(s)\,ds .
$$
The tangent weight has $|\nabla\beta|\le\beta$ and is comparable to every translate by a vector of length at most $S$. The discrepancies vanish for $|z|>t$. Let $D(t)=\int\beta d\,dx$ and $D_\epsilon(t)=\int\beta d_\epsilon\,dx$. Apply (M20) with the tangent weight and compact cutoffs increasing to one. Since $A$ vanishes outside the wedge, (M9) gives by Gronwall
$$
 D(t)\le C Y(t),\qquad D_\epsilon(t)\le C\ell_\epsilon Y(t)
 \tag{M24}
$$
for almost every time, with common constants and null set for the dyadic weights.

Apply the retarded formula of §4 to the difference of the actual limiting solution and the planar solution. The initial data agree, so there is no free term or initial sphere term. By the phase bounds, reaction $L^1$ Lipschitz estimate and bounded fields its componentwise absolute value is bounded by
$$
 C\int_{|y-x|<t}
 \left\{\frac{d(t-R,y)}{R^2}
  +\frac{d(t-R,y)+A(t-R,y)+d_{\rm sing}(t-R,y)}{R}\right\}\,dy ,
 \quad
 d_{\rm sing}=\sum_s\int r^{-2}m_s\,dp .
 \tag{M25}
$$
The force difference at fixed momentum is bounded by the field discrepancy times the phase box plus a constant times $m_s$. The singular term comes solely from the angular action on the retarded multiplier. All formulas hold at almost every vertex by Fubini, including when an upper bound on a phase integral holds only almost everywhere in space-time.

Multiply (M25) by $\beta(x')$ and integrate over the tangent plane of the vertex. Write $y=x+R\omega$, $s=t-R$. Translation by $R\omega'$ costs at most $e^S$ in the weight. Parametrize the unit sphere by $\omega_3$ and the azimuth. The $R^{-2}$ term at each $s$ is bounded by
$$
 C\int_{-1}^1\int_{\mathbb R^2}
       \beta(x')d(s,x',z+Ru)\,dx'\,du
 \le C\min\{1,D(s)/R\}.
 \tag{M26}
$$
Here the first bound in the minimum uses the fixed phase box and support, and the second changes variable from $u$ to $z+Ru$. There is an extra $R$ in the $R^{-1}$ terms. Thus the ordinary terms of that kernel cost at most $C(D(s)+R A_*(s))$. In the singular term use
$$
 d_{\rm sing}\le C d_\epsilon+C\epsilon
$$
by cutting at $r=\epsilon$, since $r^{-2}$ integrates to $4\pi\epsilon$ on the small ball. Its contribution is at most $C(D_\epsilon(s)+R\epsilon)$ with **no second logarithmic radial integration**. Consequently
$$
 A_*(t)\le C\int_0^t
 \left(\min\{1,D(s)/(t-s)\}+D(s)+D_\epsilon(s)
               +(t-s)(A_*(s)+\epsilon)\right)\,ds .
$$
Use (M24) and monotonicity of $Y$. For $Y(t)>0$ small choose dyadic $\epsilon$ comparable to $Y(t)$. The first integral is at most $C_S Y(t)(1+|\log Y(t)|)$, and so is the remaining cost. At $Y(t)=0$ send $\epsilon$ to zero. Hence
$$
 Y'(t)\le C_S(1+a(t))Y(t)(1+|\log Y(t)|)
$$
whenever $Y$ is sufficiently small. Osgood at zero implies $Y=0$ throughout the interval. This gives $A=0$ and $D=0$. In particular the weak limit is exactly the planar profile and the original translated phase approximants converge strongly in local $L^1$. Integrating over the two tangential directions was essential. A naive estimate of the unaveraged discrepancy on a small terminal shell of a cone by its area times the space-time variation has no such justification.

## 8. Upgrading the driven fields locally to a uniform bound

An $L^2$ field limit alone would not suffice to continue (M3). Here is the additional estimate. Fix a compact set of cone vertices $0\le t\le T,\ |x|\le M$ strictly before the limiting stop, in coordinates translated to a sheet as above. First,
$$
 \operatorname*{ess\,sup}_{t,x}\
 \int_{|y-x|<t}\sum_s\int
 |f_{s,j}(t-|x-y|,y,p)-F_s(t-|x-y|,y_3,p)|\,dp\,dy\ \longrightarrow 0 .
 \tag{M27}
$$
The supremum in (M27) is over this compact set. To prove it use the **unweighted** flight absolute-value inequality of §6 before taking limits, with fixed smooth $F^\eta$ on an annulus and the same radial inner cutoff at $b$. In the backward cone integral the outgoing lateral contribution is the integral in $dy$ of the discrepancy flux
$$
 \sum_s\int\big(1+\omega\cdot V_s(p)\big)
       |f_{s,j}-F_s^\eta|\,\text{cutoff}(p)\,dp,\qquad
       \omega=(y-x)/|y-x|.
$$
It bounds the tested discrepancy by a factor $1-v_{P'}>0$ for any slightly larger common fixed support $P'$. No classical trace is used. Smooth the indicator of $s+|y-x|<t$, apply the distributional inequality including its initial term and differentiate shrinking shells in the cone parameter. Fubini and one-dimensional differentiation in $t$ identify the displayed integrals for almost every vertex. They are bounded by the initial $L^1$ difference on the enlarged spatial box plus the $L^1$ norms of all positive source terms on its fixed enlarged cylinder.

These norms tend to zero in the order $j\to\infty,\eta\to0,b\to0$. Indeed the reaction difference now tends to zero by strong bulk phase convergence, and at fixed $\eta$ the field discrepancy times $\nabla_pF^\eta$ tends to zero by strong local field convergence and the identified planar fields. The other errors are exactly those of (M11), the wave-front correction of §6, the jump consistency on fixed annuli and the $O(b^2)$ inner force cost. The portion $r<2b$ on the cone costs $O(b^3)$ directly. Replacing $F^\eta$ by $F$ on the **cone** also needs justification. Put $g_\eta(s,z)=\sum_s\int |F^\eta_s-F_s|(s,z,p)\,dp$. It tends to zero in local $L^1_{s,z}$. For these planar functions,
$$
 \int_{|y-x|<t} g_\eta(t-|x-y|,y_3)\,dy
 =2\pi\int_0^t(t-s)\int_{z-(t-s)}^{z+(t-s)}
       g_\eta(s,u)\,du\,ds ,
$$
so the error tends to zero uniformly. This proves (M27).

Compare the retarded formula for $\mathcal W(f_j)$ with that for $\mathcal W(F)$ before applying the spatial convolution in Maxwell. The initial sphere discrepancy tends to zero uniformly on compact vertices. In a fixed translated box the two initial states differ only in a strip $|z|<\gamma_j$ with $\gamma_j\to0$ by the graph estimates. On any sphere of radius $t$ the angular measure of this strip is at most $C\min(1,\gamma_j/t)$, and the multiplier from the boundary integral includes a factor $t$. For the terms containing $|f_j-F|$, first discard $R<d_0$ by the uniform phase and fixed-cap field bounds. The cost is $O(d_0)$ for $R^{-2}$ and $O(d_0^2)$ for $R^{-1}$. In the angular term discard also $r<d_1$ at cost $O(d_1)$ by the test bound $C_P r^{-2}$. On the remaining compact ranges jump tests converge uniformly to their differential versions, and (M27) handles all phase differences. For reactions apply the local $L^1$ Lipschitz estimate in momentum at the cone points. Thus all these contributions vanish uniformly in the essential sense on compact sets. The only outstanding term is the electromagnetic force difference in an $R^{-1}$ integral.

For clarity the free part of that term has the required stronger convergence **after integration on the cones**. On every compact translated cylinder the free fields, including $H_L$ and their spatial convolutions, converge uniformly off any fixed-width neighborhoods of $s=0$ and $|z|=s$ to the free plane waves. For the electric wave use the surface formula (M7). When $s$ is bounded below and the observation stays away from the front, the contributing radii in the graph chart either are absent or have $\rho$ bounded below. The surface Jacobian converges to the planar one, the trace densities converge uniformly and the intersection radius tends uniformly to $\sqrt{s^2-z^2}$ inside. For the magnetic field the ordinary spherical mean of the piecewise initial values converges as well, since the angular measure of a vanishing discrepancy strip is $o(1)$ there. Its time derivative term has a regular part $O_S(1/L)$ and a surface term as in (M7) with additional directional factor $\omega\cdot n$, which converges by the same chart. The coil field is static, smooth locally and slowly varying there. Arbitrarily small spatial convolutions preserve this away-from-front convergence. In the cone force integral, the part $s<\gamma$ costs $C_S\gamma$ by boundedness. On the two bands $|z+(t-s)\omega_3\pm s|<\gamma$ the angular measure is at most $C\min(1,\gamma/(t-s))$. The radial multiplier for the force is $t-s$, giving total cost $O_S(\gamma)$ uniformly in the vertex. This proves the asserted convergence even at vertices approaching the fronts.

For the driven part define
$$
 M_j(t)=\operatorname*{ess\,sup}_{x\in\mathbb R^3}
 e^{-\langle x\rangle}|\mathcal W(f_j)(t,x)-\mathcal W(F)(t,x_3)|.
$$
The free and phase errors just considered are bounded uniformly at all vertices by the fixed cap. After the exponential weight they contribute an error $\eta_j\to0$ uniformly in $0<t<T$ by first considering arbitrarily large fixed boxes and then their complements. The true driven force involves $S_h^2\mathcal W(f_j)$. The planar driven solution is globally Lipschitz on the line, so $S_h^2\mathcal W(F)-\mathcal W(F)=O_P(h)$. Translation by $R\omega$ and by the two mollifiers costs at most $e^{S+2}$ in the weight. The remaining $R^{-1}$ term is therefore bounded to give
$$
 M_j(t)\le \eta_j+C_{P,S}\int_0^t (t-s)M_j(s)\,ds .
 \tag{M28}
$$
Gronwall proves uniform convergence of the driven fields on compact sets, in essential supremum, and of their spatial convolutions. This reasoning avoids uniform convergence of the free fields across their moving jumps.

If the translated origins recede from every sheet, the same argument works with a single homogeneous reference. In an occupied region the vacuum side fields tend to a constant locally and the cone square comparison gives the strong phase convergence directly. The free field is stationary on each fixed box for large $j$ and the driven limit vanishes. If the origins are far outside the occupied region, the driven fields there vanish by support propagation. Indeed the occupied spatial support is contained in the $t$ neighborhood of the initial occupied region by the charged number inequality. The current enters Maxwell after one convolution of radius $h$, and the free initial disturbance is confined to the $t$ neighborhood of the sheets. Thus no electric forces occur at distance greater than $t+2h$ outside the initial occupied set.

## 9. Removing the three-dimensional stop

Use the same cap $P$ chosen after (M6), increasing its fixed free-field allowance if necessary according to (M7). Both the uniform free-field and planar driven bounds are independent of this choice. It is enough to exclude a sequence $L_j\to\infty$, $h_j,\delta_j\downarrow0$ hitting the cap on $[0,S]$. Suppose such a sequence exists and take a converging subsequence of first hitting times $\tau_j\to\tau$. By (M8) the limiting time is positive. At every fixed $T<\tau$,
$$
 \limsup_j\|S_{h_j} E_j\|_{L^\infty([0,T]\times\mathbb R^3)}
 \le C_{\rm free}+C_{\rm pl}.
 \tag{M29}
$$
Indeed otherwise choose points of essential excess of the smoothed driven fields and translate about them. They either stay a bounded distance from a sheet, in which case translate to a nearest point on that sheet, or recede from all sheets. The finite number of sheets, compact unit-scale surfaces, common dilated geometry and compact rotation group give the limiting plane traces after extraction whenever needed. The local uniform bound of §8 contradicts the excess, by (M6) in the first case and zero driven limit in the second. A choice of vertices where the functions are Lebesgue representatives or of positive-measure neighborhoods of excess removes any dependence on representatives.

The contribution of $[T,\tau_j]$ to (M3) is bounded by $C_{P,S}(\tau_j-T)$ for all sufficiently large $j$, by (M8). Send $j\to\infty$ and then $T\uparrow\tau$. We obtain
$$
 P\le P_0+Q_* S(C_{\rm free}+C_{\rm pl}),
$$
a contradiction. Thus sufficiently large devices allow arbitrarily fine approximations through the whole pulse with this uniform cap. For each such fixed $L$, the compactness in §2 gives a weak solution on the full closed interval, including every endpoint by the compact-test time estimates. The field limits are strong and bounded, and the phase, controls and currents are those of (M2). The proof controls the momentum support of these solutions. It is not an assumed speed-boundary law.

The constants fixing $P$ were derived from positive gain bounds, the charged number inequality, the original side fields and the compact launches. They can be chosen independently of any sufficiently large controller window. In particular choose that window to equal one through $P+1$ and to vanish beyond a larger ball. The positive gain bounds in §1 still apply. Use the compact-law argument with that window, allowing every fixed-cap derivative and Lipschitz constant in §§2–8 to depend on it. On the resulting solutions it may be removed. Intrinsic reaction, fast kinetic transfer and gain windows, activation and cooling controls remain as prescribed. The actual powers, including those of the electrons or ash, use the full $K$ for those populations.

## 10. Energy, sharp cuts and first exits

On this common finite cap use smooth radial cutoffs identically one on a larger ball. Approximation of $C^2$ tests there suffices. The angular term on $1$ and $K$ is zero. The force power is $q E\cdot\int V f\,dp$, and the Maxwell current is exactly the same charged velocity integral. For fixed $L$ all momenta are bounded. The occupied spatial support is bounded as well. Thus $J\in L^1_tL^2_x$ and the electromagnetic energy identity follows by space smoothing, then passage in $C_tL^2_x$ for the fields and $L^1_tL^2_x$ for the source. Adding back the static coil field gives the total magnetic field $B$ and the additional work $-E\cdot J_c=0$ by causal separation. Including the ballistic neutrons, in the normalized variables the exact law is
$$
 \begin{aligned}
 \partial_t\left[\frac{|E|^2+|B|^2}{2}+\sum_s\int K_s f_s\,dp\right]
 +\operatorname{div}\left[E\times B+\sum_s\int V_s K_s f_s\,dp\right]
 &=\sum_s\int K_s Q_s(t,f)\,dp .
 \end{aligned}
$$
Spatial integration gives the global law, since the energy flux is integrable. In the calibrated retained case the right side in physical units is $n_*J_0\Lambda(17589R-B_{\rm rad}-C_{\rm ctrl})$. In a subsystem retain the actual local electric work or the Poynting flux as appropriate. A compact momentum bound matters for this argument. The general energy question for weak collisionless solutions has different sufficient conditions, for example [Sospedra-Alfonso](https://arxiv.org/abs/0910.3956).

The phase box, fixed cap and finite field bounds imply bounded number, lab kinetic, momentum and velocity fluxes. Momentum tests such as $p_i$ or $V_i$ have angular integrands bounded by $C\nu r$ near zero. Hence all source terms on those moments are bounded in the integrated spatial sense, at every fixed finite size. For any fixed finite-perimeter cut use a smooth spatial indicator approximation. The signed tested flux is bounded by the perimeter times the phase-moment flux bound. The kinetic law identifies its unique weak-star $L^\infty_t$ limit and hence all prefix integrals. Narrow continuity and the phase bound identify endpoint inventories. The exceptional set in time for a rate may depend on the cut. Each prefix identity holds at every time, and the same solution supplies all cuts. This proves the **all-momentum** sharp-cut assertion of N-468 §3, including each full cube or clipped portion. The Gauss scalar is $\int_{U_r}\rho/(\epsilon_{\rm vac}|\partial U_r|)$ in physical units, for the full charge. Its use as an observation does not turn Maxwell's equations into a scalar closure.

If first-exit histories are desired for a selected species, use the same killed passive labels as N-465 §6 in the approximate fields, with losses evaluated on the full solution. At the fixed cap no unbounded momentum trace remains. Labels are dominated by the full phase box by comparison, their outgoing flux is bounded by that box times $(V\cdot n)_+$, and limits pass compact tested losses by the local strong moment convergence of the full solution. The usual flight area formula applies by phase volume preservation and the spatial normal speed $V\cdot n$. Grazing hits have zero phase-volume contribution by its Jacobian. Only an $S$-width strip of the initial label, and of any labeled gains, can reach a given smoothly dilated cut. Their integrated number and heat are therefore $O_S(L^2)$ at that fixed cut. These surface histories concern killing labels at the first exit. Signed transport through a cut of the full population is a different measurement.

## 11. Thermal convention and the numerical operating transfer

For the hybrid model take the same calibrated launches, pressure and classical product support as in N-467. Set $J_0$ equal to one keV in joules and $C_0$ to the enclosing initial electron count. Use the true kinetic velocity $V$ up to its attainable range. The field is the coupled Maxwell field after the initial sheet release. At every time the discrepancy from the homogeneous local states is confined to a fixed physical tube of volume $O_S(L^2)$ by §2, and all moment densities at the fixed cap are bounded. Thus the N-468 comparisons for small cuts, large cuts, the inward occupied edge and width $L^{-1/4}$ annuli hold for **all** particles, with the $O(L^{8/3})$ nominal empty extension as before. In particular the measured profile temperature $m_s\operatorname{Var}(V_s)/(3J_0)$ in keV has the same limits on all the annuli. It is the calibrated classical velocity diagnostic. It is not a claim of a universal equation of state for nonquadratic dispersion.

There are two explicit options for thermal inventory.

* To retain the literal N-468 cube measurement with physical velocities, take the sum over the thermal species of $m_s|V_s-\overline V_{s,B}|^2/2$ on each intersection. In addition to the usual directed-velocity correction $\mathcal D_r$ record a separate energy
$$
 \mathcal X_r=\sum_{s\ {\rm thermal}}\int_{U_r}\int
         (K_s-m_s|V_s|^2/2) f_s\,dp\,dx .
$$
This is nonnegative for the hybrid law since it vanishes on the classical window and its radial derivative is $K'_s(1-m_s K''_s)\ge0$. It vanishes throughout the untouched plasma. All of its sharp-cut rates follow from the compact tests in §10. With $\mathcal K_{{\rm th},r}$ the true thermal-species lab kinetic energy, the measured thermal quantity is exactly $\mathcal K_{{\rm th},r}-\mathcal D_r-\mathcal X_r$. Use the true lab flux and work in N-468 §4 and add $\dot{\mathcal X}_r$ to otherLoss alongside $\dot{\mathcal D}_r$. The cube correction uses the moments $m_s V_s$, not physical momentum $p$ on the nonquadratic tail. No particles are omitted.
* To use all the true thermal kinetic energy after the subtraction of directed motion, in each full cube let $\bar p_B$ be its species mean momentum. Use the convex relative energy
$$
 K(p)-K(\bar p_B)-V(\bar p_B)\cdot(p-\bar p_B).
$$
This is nonnegative, agrees with the classical expression on the calibrated supports and sums over each whole cube to its lab energy less $N_B K(\bar p_B)$. For an intersection with count and momentum $N_U,P_U$ the directed correction is $N_U K(\bar p_B)+V(\bar p_B)\cdot(P_U-N_U\bar p_B)$. It is Lipschitz on $0\le N_U\le N_B,\ |P_U|\le P N_U,\ |P_B|\le P N_B$ with zero extension at vacuum. Differentiation through $\bar p_B=P_B/N_B$ costs only $N_U/N_B$ by the bounded momentum support and bounded first two derivatives of $K$. Use only its signed derivative in otherLoss. This changes the high-energy diagnostic, while retaining all the thermal-species lab energy in the sum of thermal and directed energies.

Either convention agrees with the homogeneous thermal inventory in every untouched cube. Cubes intersecting the affected layer are contained in a slightly thicker $O_S(L^2)$ tube. The common cap bounds their total discrepancy by $O_S(L^2)$, uniformly in the clipped label. On all sufficiently small core cuts every contributing cube is untouched. The full particle inventory needs no transfer or momentum-resolution term. In the N-469 variant the only fuel sink is the activated burn, the full electron count is constant in the enclosing cut, and no auxiliary input or ash exhaust is present. N-469 (R7) yields the all-prefix lower bound $J_0 C_0 t(0.00074-C_S/L)$ for $3500$ times the actual event count in keV less the actual deposited heat. The error is proportional to $t$ because the compact source powers agree outside the fixed tube at **each** time. Use the occupied nominal count $C_0$ in this comparison. The full thermal and lab power formulas and the strict absorbed gain threshold 16 then follow by the following comparison.

* Take the observations, preassigned control domains and full-volume conventions of [N-468](circular-spatial-performance.md). Use its signed thermal and particle fluxes from this one Maxwell solution, with the first thermal convention above. Choose a representative of every time slice by differentiation of the narrowly continuous measures. The uniform phase bounds and equality on untouched open cones persist at each time by testing inside those cones and taking limits. Thus all compact moment and local power comparisons hold for the actual time slices, and the signed rates use the weak limits of §10.
* The annuli have volume at least a constant times $L^{11/4}$. Relative errors from the wave regions and empty extension are $O_S(L^{-3/4})$ and $O(L^{-1/12})$. Hence the strict density and temperature margins of N-469 survive for all measurements by continuity of the centered moments away from vacuum. The thermal and particle floors inside the core hold exactly as for the reference on every sufficiently small cut, since the innermost half of the core by volume has positive reference clearance. For the other cuts the design count is bounded below by a positive multiple of $L^3$, so the strict margins absorb both absolute errors uniformly.
* Use the actual charged transits in the number ledger. Fuel loss is the number of accepted events. In the N-468 notation put
$$
 \mathrm{otherLoss}=[L_f+C_{\rm ctrl}]_r+
       \Phi_{{\rm th},r}-\int_{U_r} E\cdot J_{\rm th}\,dx+
          \dot{\mathcal D}_r+\dot{\mathcal X}_r .
$$
  The deposited rate is $[P_{\rm tr}]_r$, including the slow helium share. Radiation is separate. These ledgers are exact on every prefix by §10. The whole-device release is at least $(16.34-O_S(1/L))\,50J_0 C_0$, using N-469 and the **occupied** volume error. Preparation costs $50J_0 C_0$ with zero subsequent auxiliary input, so the absorbed gain exceeds 16 eventually. The older N-462 controls have their distinct $3422.5J_{\rm tr}$ deposition bound and gain 13. The pressure match is an initial condition. No assumption of isobaricity in the affected tube enters.

This proof uses a specified hybrid dispersion for the numerical application. True relativistic launch-level pressure and daughter kinematics require a separate recalibration for the reason in §1. The energy removal, ideal material isolation, field preparation and per-cycle electrical accounts retain the stated external hypotheses of N-468 and N-469. The construction gives no bound on a commercially attainable size or a realizable transport of the extracted heat to hardware.


## 12. Bounded angular rates, including zero

For each species independently, alongside the rates of §1, one may alternatively use either no angular scattering or a positive $C^2$ frequency on $r>0$ with
$$
 \sup_{0<r<1}\left(\nu(r)+\frac{|r\nu'(r)|^2}{\nu(r)}\right)<\infty .
$$
Examples include a positive smooth regularization of inverse-cube scattering at zero, a constant angular rate and a bounded low-speed power law with controlled logarithmic derivative. No lower bound at high speed enters. For a species of this type the retarded angular kernel on the compact support is bounded even at zero. There is no need for that species' weighted momentum variation in (M25) if all species have this type. I explain the mixed case separately below.

For the moment suppose all rates have this bounded type or vanish identically. Replace §§5.3–5.5 by the following first derivative estimate. Retain the extended Lipschitz fields and the signed prescribed compensation (M10). It has a spatial derivative of bounded variation at each time after integration over the normal circle and momentum, since the fronts are moving endpoints of intervals with bounded smooth densities and the extended field is Lipschitz. Both its first momentum derivative and the integrated spatial derivative of its mollification have bounds independent of smoothing.

Use the same prescribed-field approximation with angular coefficient $\nu_\lambda(r)=\nu^{\rm ext}((r^2+\lambda^2)^{1/2})$ or zero, with constant high extension on the positive branch. Take the same logarithmic smoothing as in §5.1. The bound on the squared derivative divided by the rate persists by Cauchy–Schwarz. The uniform bounds $\nu_\lambda\le C$ and $r|\nu_\lambda'|\le C\sqrt{\nu_\lambda}$ hold at every radius. The base $L^2$ test with $\langle p\rangle^4$ uses only its bounded logarithmic derivative, bounded fields and fixed sources, so it does not require any angular lower bound. This gives the same large-radius tails. The convergence proof of §5.2 still applies. On an annulus every positive species has a lower bound and hence the angular derivative estimate needed for (M11). For zero scattering that commutator is absent.

For a smooth approximate profile $F$ write $g=\nabla_p F$, $Y=(F_z,g)$, and $\mathcal R_j=(A_jp)\cdot\nabla_p$ with $A_j$ the fixed skew rotation matrices. Since
$$
 \nabla_p\mathcal R_jF=\mathcal R_jg+A_j^{\mathsf T}g,\qquad
 \mathcal R_j^2 F=(A_j^2p)\cdot g+(A_jp)\cdot\mathcal R_jg,
$$
direct differentiation gives
$$
 L Y=C_0 Y+\sum_j M_j\mathcal R_jY+
 \binom{\partial_z U}{\nabla_p U},
 \qquad M_j|_g=2\nu A_j^{\mathsf T}+\nabla_p\nu\otimes (A_jp).
$$
Here $U=Q_\lambda(F)+R_\lambda$, the notation for $L$ is that of §5.3, and $M_j$ is zero on the spatial component. The matrix $C_0$ is bounded uniformly, using the derivative bounds on the prescribed fields, velocity, $\nu$, and $r\nu'$. No derivative of an initial step occurs in that matrix. Moreover
$$
 |M_j|\le C\sqrt{\nu},\qquad |\mathcal R_j M_j|\le C .
$$
The angular derivative does not differentiate the radial factors in $\nabla_p\nu=(\nu'(r)/r)p$. The coefficients vanish on the zero-scattering branch. As in (M18), without any weights, the compact reaction gain and loss formulas give
$$
 \sum_s\int(|\partial_z U_s|+|\nabla_p U_s|)\le C\left(1+\sum_s\int |Y_s|\right).
$$
The spatial derivative of each input replaces its time derivative in that estimate. The inverse-center formula treats the incident momentum derivatives at the compact accepted kernel. The base signed smooth clip is Lipschitz uniformly.

Append the small component $\tau\langle p\rangle^{-6}$ to $Y$, padding $M_j$ by zero blocks. Its additional bounded coefficient changes nothing in the estimates. Put $N=|Y|>0$ and $\eta=Y/N$. When testing by $\eta$ the angular dissipation is $\int N\nu|\mathcal R_j\eta|^2$. The first-order angular term satisfies the exact identity
$$
 \int\eta^{\mathsf T} M_j \mathcal R_jY
 =-\int N(\mathcal R_j\eta)^{\mathsf T}M_j\eta
   -\int N\eta^{\mathsf T}(\mathcal R_j M_j)\eta .
$$
This follows by integrating by parts in the rotation variable and uses no symmetry of $M_j$. Young absorbs the first term by half the dissipation and $C\int N$. The second term costs $C\int N$. The ordinary added diffusion is dissipative in the same first-power test. The initial $L^1$ norm of $Y$ is uniformly bounded because the mollified spatial step has bounded total variation and the radial data have compact smooth momentum support. Gronwall and $\tau\downarrow0$ give the uniform derivative bound
$$
 \sup_t\sum_s\int(|F_{s,z}|+|\nabla_p F_s|)\le C .
$$
Pass to the limit as in §5.5. This proves the required unweighted momentum variation with a constant independent of time. The remaining comparison uses only the first line of (M20), (M24) with $D$, and (M25) without $d_{\rm sing}$. No second logarithm or angular corrector appears. All other steps of the continuation and cut proof remain valid.

For a mixed collection of rates define the weighted discrepancy $d_\epsilon$ with test (M22) only for singular-rate species. Give the other species unit weight. Formula (M21) remains valid in this mixed norm provided a change in the input of an unweighted species contributes to a weighted species only through a bounded smooth profile, a separated product window or bounded coefficients of the weighted species' own loss. This holds for the stated reactive law. The scalar moment terms cost the unweighted $L^1$ norm, the only pointwise loss multiplier is on the same species, and the charged product is away from zero. In the planar derivative estimates first sum the unweighted variation estimates of both species groups. For bounded-rate species use the direct gradient and spatial derivative calculation above. Also append $F_t$ to the vector $(F_z,\nabla_p F)$. Its equation has source $-(e_t+V\times b_t)\cdot\nabla_p F+\partial_t U$ and has the same bounded coefficient and first-power estimates. For singular-rate species retain the unweighted pair $(DF,F_t)$ of §5.4 and also estimate $F_z$ separately in unweighted $L^1$ using
$$
 L F_z=-(e_z+V\times b_z)\cdot\nabla_p F+\partial_z U.
$$
The angular operator commutes with spatial differentiation. This costs at most $C\int|\nabla_p F|+\int|\partial_z U|$, with the first term bounded by (M14) for $j=0$. Spatial derivatives of the measured controls and products use only the summed $F_z$ norms, and the time derivatives use the summed compact $F_t$ norms. Both known front derivatives of (M10) have the required integrated bounds. Thus the unweighted estimates for all species, including these appended derivatives, obey one closed Gronwall inequality. The logarithmic estimate of §5.4 for the singular species is then obtained with the unweighted cross inputs already bounded. This supplies the mixed version of (M20) and completes the same continuation proof for such mixtures.
