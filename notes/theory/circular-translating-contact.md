# A moving inner pressure interface with a stationary exterior

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-510` |
| Title | A moving inner pressure interface with a stationary exterior |
| Kind | proof |
| Addresses | `G-1`, `G-4`, `G-7`, `G-8`, `Q-28` |
| Depends on | [N-500](circular-ideal-motion.md), [N-508](circular-local-cauchy.md), [N-509](circular-fixed-mass.md) |
| Dependency requirement | A corrected equilibrium with a shell of positive pressure, two positive mass densities and adiabatic exponent greater than one |
| Produces | Ideal solutions with constant velocity at the inner interface, a transition in the shell and a fixed outer interface |
| Difficulty | Research. Weak momentum has to hold for independent tangential tests across a moving contact. Matching the magnetic divergence requires exact local agreement in open collars. |
| Status | Verified for specially prepared launches. The inner surface translates without changing its shape. The general moving boundary problem remains open. |
| Lean evidence | [layer](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorDriftMHD.lean), [momentum](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDriftWork.lean), [solution](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDriftSolution.lean), [motion](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDriftMotion.lean), [travelling_family](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDriftDevice.lean), [uniform_solution](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDriftUniformSolution.lean) |
| Audit evidence | Circular and full checks at [3f5141d4](https://github.com/siddhartha-gadgil/PlasmaLean/tree/3f5141d4) covering 62,861 circular and 127,442 total project declarations. |
| Last updated | 2026-12-29 |

## The moving example

Let $D$ and $E$ be the regions inside the inner and outer pressure surfaces. For a constant velocity $c$, there is a positive interval on which the core moves by $x\mapsto x+tc$, while the outer sheet and the vacuum gap stay fixed. The flow solves the compressible ideal equations in the sense of [N-500](circular-ideal-motion.md), including the momentum identity for every admissible test. For any prescribed bound on $|c|$ a common interval works for all those velocities with the same reference densities.

The [motion law](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDriftMotion.lean) gives

$$
 d_{\rm H}(\Sigma_i(t),\Sigma_i(s))
 =d_{\rm H}(D(t),D(s))=|t-s|\,|c|.
$$

The upper bound follows by matching labels. For the reverse bound use an extreme point in the direction of the displacement on the compact initial surface or on the closed core. Thus a change of parametrization alone cannot account for the motion.

## The preparation

Take a smooth compact cutoff $\phi$ equal to one on $\overline D$ and supported inside $E$. The launch velocity is $c\,\chi(3\phi-1)$, with $\chi$ a smooth step equal to zero for nonpositive arguments and to one for arguments at least one. Choose an interior shell band on which to solve [the localized problem](circular-local-cauchy.md). At the low end compare with the stationary solution. At the high end compare with the Galilean translate having velocity $c$, unit relative density and magnetic field $G(x-tc)$, where $G$ is the original shell field. For short times the translated arguments stay in the region of regularity.

[Finite propagation](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorDriftEdges.lean) makes both comparisons exact on open subbands. The physical layer $1/8<\phi<7/8$ therefore admits smooth extension of its velocity by the two constants. To propagate zero divergence, use the induction equation in the band and modify the transport velocity only near edges where the divergence is already known to vanish. Its flow keeps the argument inside the band. [The resulting local equations](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorDriftMHD.lean) do not depend on any magnetic continuation across a pressure jump.

## Weak momentum

Write $P_t$ for the resulting flow and choose the time so that $|\phi(P_t x)-\phi(x)|<1/128$. For $\phi(x)$ outside $[7/32,25/32]$ the deformation gradient is the identity and the material acceleration is zero. Consequently the work in reference coordinates agrees with the equilibrium first variation there.

Pull back a pair of admissible plasma tests separately by $P_t$. At the inner interface translation preserves the derivative of the parametrization. At the outer interface the flow is the identity. Hence both normal trace conditions pass to the equilibrium tests, with no constraint added on tangential slip.

The image of the compact transition set lies in $5/32<\phi<27/32$, a band contained in the moving shell. Replace the spatial shell test by a compact test agreeing on a neighborhood of this image. The difference between actual and static work is unchanged by this replacement. The two remaining terms vanish separately by the local momentum equation and the static interior equation. This proves [the shell work identity](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDriftWorkShell.lean). The equilibrium momentum equation now cancels the boundary work of both interfaces and the vacuum. [The complete equations](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDriftJoin.lean) include the static outer vacuum solution.

## Small motions on a common time interval

The support of the launch is fixed and its order-eight energy is bounded uniformly on any bounded set of velocities. Thus [N-508](circular-local-cauchy.md) supplies a common existence time. The band comparisons and bounds needed to integrate the flow remain uniform. The [resulting family](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDriftUniformSolution.lean) converges to equilibrium as $c\to0$, uniformly in time and material label in displacement, velocity, relative density and magnetic field. In the shell layer the Eulerian comparison includes spatial derivatives through order four. [Interior regularity](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorDriftJetTheorem.lean) holds on the moving open cells. Across the contact even the equilibrium magnetic field can jump.

For a positive vertical speed $a$ write $c=a e_z$. The exact translation carries each of the two marked embedded magnetic tori to the torus with its height increased by $ta$. The [transported field](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDriftRotational.lean) has the same rotational transform and the marked poloidal loops have the same circulation. Write $K$ for the kinetic functional in the normalization of N-500. If the maximum speed throughout the motion is bounded by $r$, then

$$
 0<\mu\rho |D|\,|c|^2 \le K(t)
 \le \mu\big(\rho |D|+\sigma |E\setminus D|\big)r^2 .
$$

The lower bound is the core contribution alone. The [common interval theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDriftUniformPulse.lean) chooses the time before either the kinetic tolerance or the field tolerance. Every sufficiently small positive vertical speed satisfies both. There is no numerical lower bound on the duration in this argument.

## Paired changes in the shell

Assume $p>q>0$. Write $\beta=\sqrt{2\mu(p-q)}$. At a supporting plane of the inner surface the shell field is tangential and has length at least $\beta$ by pressure balance. The [collar construction](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDriftMagneticGap.lean) uses nearby rays in opposite directions to locate a negative and a positive rate for the relative density. At those points there is also a transverse magnetic component. For $V=f c$ the two material rates at launch are
$$
 -\nabla f\cdot c,\qquad (\nabla f\cdot G)c-(\nabla f\cdot c)G .
$$
Projection perpendicular to $c$ removes the first term of the magnetic rate. The [two-ball result](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDriftMagneticSolution.lean) chooses a profile and a thickness parameter $0<h\le R$ for any prescribed $R>0$. For each nonzero velocity in the bounded family, set $b=|c|/h$. In two disjoint open balls of material labels there is an initial subinterval such that for any $s<t$ in that subinterval,
$$
 \left|\frac{n_t-n_s}{t-s}\mp b\right|\le b/4,
 \qquad
 \frac{|B_t-B_s|}{t-s}>\beta b/4 .
$$
Here all readings are at the same material label, with the two signs corresponding to the two balls. The balls and the subinterval can depend on the velocity. No uniform volume or amount of change follows as the thickness decreases.

## Scope of the example

An arbitrary duration $S$ can be obtained on the same domains by slowing the motion from $T$ to $S$ and replacing both reference densities by their values divided by $(T/S)^2$. [The final deformation and kinetic bounds](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDriftDevice.lean) are unchanged. The two mass densities are fixed only in the preceding local theorem. All these statements concern ideal evolution. Coupling the moving pressure interface to the reacting kinetic pulse is a separate question.

The construction bypasses the analytical difficulty of solving a general evolution problem for a current sheet. For comparison, [Trakhinin, equations (9)–(10) and footnote 2](https://www-users.york.ac.uk/~ki502/existence_compressible.pdf#page=5) discusses zero velocity jump with noncollinear traces. The positive lower bound involving the jump in [Zhang, equation (1.40)](https://www.zhangjy9610.me/publication/CMHDVS.pdf#page=12) is unavailable here. The [plasma–vacuum interface of Secchi and Trakhinin](https://arxiv.org/abs/1301.5238) is a different boundary problem. We use the exact translated states at the inner interface and the exact equilibrium at the outer one. This gives no existence theorem for arbitrary changes of shape.

[N-512](circular-expanding-core.md) allows the core to change volume. [N-513](circular-spatial-duration.md) obtains prescribed duration at fixed initial densities by scaling the vessel.
