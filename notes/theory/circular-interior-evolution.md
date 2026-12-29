# Nonstationary ideal pulses inside the magnetic core

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-504` |
| Title | Nonstationary ideal pulses inside the magnetic core |
| Kind | proof |
| Addresses | `G-4`, `G-7`, `G-8`, `Q-28` |
| Depends on | [N-500](circular-ideal-motion.md), [N-503](circular-fourth-moment.md) |
| Dependency requirement | Positive core pressure, a locally vacuum magnetic field, and the whole-space symmetric hyperbolic Cauchy theorem |
| Produces | Small compressive ideal solutions with stationary interfaces and a time scaling law |
| Difficulty | Research. An auxiliary whole-space magnetic field must agree on a collar with the actual device, and that agreement must persist. |
| Status | Classical proof with the external Cauchy theorem. Lean constructs small data, transfers local Eulerian solutions to the device and verifies the rescaling. The whole-space Cauchy theorem remains external. |
| Lean evidence | [pulse_from_eulerian](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorEulerian.lean), [core_solution](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorGlue.lean), [Solution.dilate](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDilationSolution.lean), [Cell.duration](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDilationInterior.lean) |
| Audit evidence | Circular and full checks at [33d263c4](https://github.com/siddhartha-gadgil/PlasmaLean/tree/33d263c4) covering 61,034 circular and 125,615 total project declarations. |
| Last updated | 2026-12-29 |

## The local result

Fix a corrected wall equilibrium as in [N-500](circular-ideal-motion.md), permeability $\mu>0$, core pressure $p>0$, positive core and shell mass densities $\rho,\sigma$ and $\gamma>1$. For every $\epsilon>0$ there is a $T>0$ and an ideal solution on $[0,T]$ with the original geometry at launch and

$$
 0<\mu\rho\int_{\rm core}|u_0|^2<\epsilon.
$$

The velocity vanishes off a compact subset of the core. The two pressure interfaces, shell and exterior vacuum stay fixed. At an interior point $x_*$ on the original axis the particle moves and its density changes at every sufficiently small positive time. In fact one may choose the initial divergence there to be negative.

This is a perturbation of the ideal configuration at launch. Its force equation contains inertia. It is separate from the [reacting kinetic pulse](circular-unified-pulse.md). It leaves the existence problem with moving interfaces open.

## A whole-space problem matching the device

Choose radii $0<a<b<c<d$ so the closed ball of radius $d$ around $x_*$ lies in the open core. Use coordinates $y=x-x_*$. Let $\chi$ be a smooth cutoff equal to one near $0$ and supported in $|y|<a$, and take

$$
 u_0(x)=\eta\,\chi(y)(e-y)
$$

for a nonzero vector $e$ and a positive $\eta$ small enough for the kinetic bound. Then $u_0(x_*)=\eta e$ and $\operatorname{div} u_0(x_*)=-3\eta$. The [formal data lemma](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorVelocity.lean) also gives a compact velocity with both quantities nonzero in any such open ball.

Write $F$ for the actual core magnetic field. It is smooth in the ball, since it has zero curl and divergence there and each component is harmonic. Put $h_*=F/\sqrt{\mu}$. To obtain a solenoidal extension set

$$
 A(x)=\int_0^1 s\, h_*(x_*+sy)\times y\,ds .
$$

The curl of the integrand is $\partial_s(s^2h_*(x_*+sy))$. Cut off $A$ smoothly inside the radius $d$ ball with a cutoff identically one on a neighborhood of the closed radius $c$ ball. The curl $h_0$ of the resulting compact vector field agrees with $h_*$ on that neighborhood.

Use [Tice, *Quasilinear symmetric hyperbolic systems*, Theorem 3.4.1](https://www.math.cmu.edu/~iantice/notes/quasilinear_hyperbolic_systems.pdf#page=32) on $\mathbb R^3$. The background pressure is $p$, the pressure and entropy perturbations are zero initially, the entropy background is zero and the polytropic constant is $p/\rho^\gamma$. The velocity and magnetic data are $u_0,h_0$. They satisfy the Sobolev and divergence requirements for any integer $k\ge8$.

Thus for a short time there are a positive total pressure $P$, a positive relative density $n=(P/p)^{1/\gamma}$, a velocity $u$ and a normalized field $h$, with $D_t=\partial_t+u\cdot\nabla$, satisfying

$$
 D_tP=-\gamma P\operatorname{div}u,\qquad
 \rho nD_tu+\nabla P=(\operatorname{curl}h)\times h,\qquad
 D_th=(h\cdot\nabla)u-h\operatorname{div}u,\qquad
 \operatorname{div}h=0.
$$

The advected entropy stays zero. The Sobolev bounds on the state and its time derivative give continuity in $H^{k-1}$ for the perturbations. Substitution into the equations gives continuity of the first and second time derivatives in $H^{k-2}$ and $H^{k-3}$ respectively. Sobolev embedding gives joint $C^2$. Apply the theorem also with initial velocity $-u_0$, reverse time and negate that velocity to obtain the backward solution. The equations match the first and second time derivatives at zero. Restrict to a smaller closed time interval so all differentiability assertions extend across its endpoints.

## Why the outer motion stays exactly at rest

On $a<|y|<c$ the equilibrium $(p,0,h_*)$ solves the same system. For a unit vector $\xi$ the spatial coefficient in the variables $(P,u,h)$ is
$$
 A(\xi)=(u\cdot\xi)A_0+
 \begin{pmatrix}
 0 & \xi^T & 0\\
 \xi & 0 & \xi h^T-(h\cdot\xi)I\\
 0 & h\xi^T-(h\cdot\xi)I & 0
 \end{pmatrix},
 \qquad
 A_0=\operatorname{diag}((\gamma P)^{-1},\rho n I,I).
$$
Both matrices are symmetric and $A_0$ is uniformly positive on a compact subannulus and short closed time interval.

Choose $a<a'<b<c'<c$. On this closed subannulus let $Z$ be the difference between the moving state and the stationary one. The coefficient difference multiplying derivatives of the equilibrium is bounded by a constant times $|Z|$. Thus $e=Z^TA_0Z$ and $j_i=Z^TA(e_i)Z$ satisfy

$$
 \partial_t e+\operatorname{div}j \le C e,\qquad |j\cdot\nu|\le v e
$$

for finite constants $C,v>0$ and any unit $\nu$. Here $e_i$ are the coordinate vectors. The first estimate follows by the product rule and symmetry, with coefficient derivatives bounded by the classical norms. Integrate on $a'+vt<|y|<c'-vt$. At both boundaries the domain shrinks at speed $v$, giving a total boundary contribution bounded above by zero. The initial integral vanishes. Grönwall's inequality and continuity force $Z=0$ on this shrinking annulus.

Take $T$ so small that $a'+vT<b<c'-vT$. On $\Omega=\{|y|<b\}$, the velocity then vanishes outside the compact ball $|y|\le a'+vT$. Only the equation in the annulus was used to show this. The auxiliary field outside $|y|<c$ can exert forces there without disturbing this conclusion.

## Returning to the original device

Use $G=\sqrt{\mu}h$ on $\Omega$. The equations give $D_t n=-n\operatorname{div}u$, induction for $G$, and

$$
 \mu \rho n D_tu=\operatorname{div}\left(G\otimes G-
     \left(\tfrac12 |G|^2+\mu p n^\gamma\right)I\right).
$$

These are the [interior equations](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorDynamics.lean). The [flow construction](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorFlow.lean) uses a velocity extension with compact support in space and time. For the resulting material map $\Phi$, $J=\det D\Phi$ satisfies $\dot J=J\operatorname{div}u(t,\Phi)$. Uniqueness in the transport equations gives

$$
 n(t,\Phi(t,x))=J(t,x)^{-1},\qquad
 G(t,\Phi(t,x))=D\Phi(t,x)F(x)/J(t,x).
$$

[Lean verifies this transfer](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorEulerian.lean). Outside the compact support the original motion is the identity. The change of the weak momentum functional has compact support inside $\Omega$ and vanishes on interior tests. Multiplying the original tests by a cutoff equal to one on that compact set therefore gives zero change even on tests reaching the interfaces. The unchanged shell and vacuum satisfy the original equilibrium pairing, giving the [full ideal solution](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorGlue.lean).

Finally $\partial_t\Phi(0,x_*)=u_0(x_*)\ne0$ and $\partial_t n(t,\Phi(t,x_*))|_{t=0}=3\eta$. For small positive $t$ the displacement exceeds $t|u_0(x_*)|/2$ and the density is strictly larger than its starting value. This proves the local claim.

## Duration and density

Choose a smaller $T$ if necessary so both strict inequalities hold throughout $(0,T]$. For a desired duration $S>0$, put $\lambda=T/S$, replace $\Phi(t)$ by $\Phi(\lambda t)$, and replace $\rho$ by $\rho/\lambda^2$. Inertia is unchanged at corresponding times since acceleration acquires $\lambda^2$. The kinetic energy is unchanged for the same reason. Pressure and magnetic field are evaluated at the old time. The [general theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDilationSolution.lean) rescales both masses. The [interior version](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDilationInterior.lean) leaves the shell density fixed. The allowed core density may be very large. No conclusion about long-time survival at prescribed density follows from this change.

The [quantitative family theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDilationEulerian.lean) strengthens the time statement for a supplied Eulerian solution. On a fixed small ball, the material trajectories and relative densities separate at any two different times by lower bounds proportional to the time difference. The constants in these bounds scale with $\lambda$. One can arrange positive lower and upper bounds on kinetic energy independent of $S$, with the upper bound below $\epsilon$.
