# When the initial velocity controls the moving pressure interfaces

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-500` |
| Title | When the initial velocity controls the moving pressure interfaces |
| Kind | proof |
| Addresses | `G-4`, `G-7`, `G-8`, `Q-28` |
| Depends on | [N-497](circular-nonlinear-minimum.md), [N-499](circular-vacuum-derivative.md) |
| Dependency requirement | The launch equilibrium, coercive shape estimate, vacuum derivative and weak ideal equations |
| Produces | Energy conservation and an interface bound for any supplied smooth ideal solution |
| Difficulty | Research. Tangential motion can be large and the energy alone does not bound the seventh Fourier moment. |
| Status | Lean verifies the stationary solution and the conditional estimates. General moving-interface existence and continuation remain open. See N-504 for interior motions. |
| Lean evidence | [Rest.solution](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionRest.lean), [conserve](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionGraphs.lean), [estimate](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionEstimate.lean), [LowModes.no_exit](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionSpectrumTail.lean), [logarithmic](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionSpectrumExamples.lean) |
| Audit evidence | Circular and full checks at [07a35bb8](https://github.com/siddhartha-gadgil/PlasmaLean/tree/07a35bb8) covering 60,052 circular and 124,633 total project declarations. |
| Last updated | 2026-12-29 |

## Two distinct evolution problems

The ideal problem below concerns the equilibrium at launch. The released six-species kinetic system in [N-494](circular-unified-pulse.md) has different equations. Its angular noise is treated in [N-501](circular-angular-motion.md).

## Which equations imply the estimate?

Use the [two independent plasma maps and a vacuum chart](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionData.lean) on a compact time interval, with joint $C^2$ regularity and positive Jacobians. The plasma maps take the initial cells to the regions cut out by the moving chart. The [spacetime inverse function theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionTraceInverse.lean) and the [two shell boundary components](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionTraceFaces.lean) give [matching normal velocities](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionTrace.lean). Tangential velocities may differ.

Each plasma carries the initial magnetic flux by the Piola map. Its mass density and pressure at the image of a point with Jacobian $J$ are $\rho_0/J$ and $p_0 J^{-\gamma}$, with $\gamma>1$. The vacuum obeys the variational Maxwell equation with transported moments. With permeability $\mu$, the spatial momentum equation pairs the magnetic and pressure stress

$$
 B\otimes B-(|B|^2/2+\mu p)\operatorname{Id}
$$

with the velocity gradient of each admissible test and adds $\mu\rho$ times material acceleration paired with the test. The sum across the three regions vanishes. The vacuum has neither inertia nor pressure. Tests have matching normal traces and vanish on the fixed wall. [All terms are integrable](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionIntegrability.lean).

Use the actual velocities as tests. [Material differentiation](../../PlasmaLean/Design/CircularMovingGraphWallFiniteMaterial.lean) and [N-499](circular-vacuum-derivative.md) identify twice this work with the derivative of the full energy. For identity maps at launch let $K(t)$ be the sum of the two kinetic energies in magnetic units and $V(t)$ the total potential. The [exact balance](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionKinetic.lean) is

$$
 V(t)-V(0)=K(0)-K(t).
$$

The [stationary launch](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionRest.lean) itself satisfies every test. In that proof the total pressures agree at each interface. A [variation of volume](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionRestVolume.lean) handles the wall term.

## What happened to the material displacement bound?

Pull each material trajectory back by the vacuum chart. The resulting maps preserve their reference cell. Uniform continuity in time and [a common inward deformation](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionChain.lean) join sufficiently close maps by smooth comparisons inside that cell. Connectedness gives a finite chain from the identity. [Changing the comparison chart](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionChange.lean) at the last time still preserves these comparisons, so [the fluxes are correct](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHistory.lean) even when the particles have traveled far.

Let $f,g$ be the two normal heights. At a small chart with small order-seven Fourier radius, [the shape and mass bound](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionEstimate.lean) controls the sum $D$ of the two area-weighted squared heights by

$$
 D/2\le K(0)-K(t)\le K(0).
$$

The proof also bounds the two half-order loads and the squared aggregate density error. Here the small chart is a supported displacement with both sup norm and derivative norm at most $1/4$ that gives the specified normal graphs pointwise.

## A necessary condition for exit

For the Fourier weight $R_k$ used in the equilibrium construction put

$$
 a_k=R_k^7\bigl(|\widehat f_k|+|\widehat g_k|\bigr),\qquad
 r_7=\sum_k a_k.
$$

Take any fixed finite set of modes $S$. Cauchy–Schwarz and Parseval give [a geometric constant](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionSpectrumFinite.lean) $B$ such that

$$
 \left(\sum_{k\in S}a_k\right)^2\le
 B\left(\sum_{k\in S} R_k^{14}\right)K(0).
$$

Suppose $r_7$ is continuous and starts below $\epsilon$, within the proven small radius. Impose the chart and Fourier regularity conditions only at prospective crossings. Fix $0<r<\epsilon$. If the right side above is below $r^2$, [a crossing would require](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionSpectrumCrossing.lean) more than $\epsilon-r$ outside $S$. Therefore a [single bound on this complementary tail](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionSpectrumTail.lean) at a crossing prevents exit.

In particular a uniform bound on $\sum_k w_k a_k$ suffices for **any** nonnegative weight tending to infinity off finite sets. Indeed, the total weighted sum divided by the minimum weight outside $S$ controls that tail. The [proof](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionSpectrumWeight.lean) also works with separate bounds for the two labels. One can use $\log R_k$ or $R_k^\alpha$ for any $\alpha>0$. The [order-thirteen bound](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionNoExit.lean) is a convenient stronger hypothesis.

The kinetic threshold is chosen after the tail condition. A cutoff chosen after observing the whole solution would not give a uniform stability theorem. Propagation of the tail bound and general moving-interface existence remain open.

## A smaller regularity requirement and moving examples

[N-503](circular-fourth-moment.md) gives a related estimate in the fourth moment with explicit control of height and slope. [N-504](circular-interior-evolution.md) constructs nonstationary motions in the core using a classical local existence theorem. Both interfaces stay fixed in those examples.

[N-508](circular-local-cauchy.md) and [N-509](circular-fixed-mass.md) supply a direct Lean proof of interior motion. [N-510](circular-translating-contact.md) proves local existence for a translating inner sheet and a fixed exterior.
