# An exact launch test for the moving outer sheet

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-521` |
| Title | An exact launch test for the moving outer sheet |
| Kind | proof |
| Addresses | `G-4`, `G-8`, `Q-28` |
| Depends on | [N-516](circular-outer-rigidity.md) |
| Dependency requirement | An ideal solution on a connected nontrivial interval through zero, with the wall, pressure and regularity assumptions of the ideal model |
| Produces | A necessary bilinear boundary identity and two obstructions to extending instantaneous data |
| Difficulty | Research. The field minimizing magnetic energy in the gap varies with the sheet. Its response must be computed in a fixed space. |
| Status | The identity and the counterexamples are proved. A time interval of motion for compatible data remains open. |
| Lean evidence | [Small data](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchSmall.lean), [projected derivative](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchProjected.lean), [identity](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchCompatibility.lean), [tuning](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchThreshold.lean) |
| Audit evidence | Circular and full checks at [e9bd65c9](https://github.com/siddhartha-gadgil/PlasmaLean/tree/e9bd65c9) covering 68,436 circular and 133,017 total project declarations. |
| Last updated | 2026-12-29 |

## What can go wrong at time zero

There are two different questions about launch. Does a velocity satisfy the equations at the reference instant? Can it be the velocity of a solution on an interval? The distinction matters even when the initial velocity is very small.

Fix the outer torus $\Gamma$, an open neighborhood of it, and a positive energy ceiling. Cut off a sufficiently small nonzero combination of translation and uniform dilation inside that neighborhood, away from the inner surface and the wall. The [construction](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchSmall.lean) gives a smooth compactly supported velocity and a path solving the ideal equations on the singleton $\{0\}$. The launch kinetic energy is positive and below the chosen ceiling. No solution on a connected nondegenerate interval through zero can reproduce this velocity in a shell collar. A [separate restriction](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchSpinRigid.lean) includes rotations. These statements concern initial velocities in a neighborhood of the face. Changing the derivative in the normal direction can change the conclusion.

## Response of the vacuum

Write $X$ for the initial velocity in the shell and $Y$ for a material lift of the same normal motion into the gap. Transport the field in the gap back to the initial gap by the Piola map. The constraints on the fluxes then define a fixed affine space of admissible fields. Its space of differences consists of perturbations with zero moments. Denote orthogonal projection onto this space by $\Pi$.

At each time the minimizing field is orthogonal to that space in the transported metric. If $A_t$ is the metric operator, $A_0=1$, and $b_t$ is the pulled back field, then
$$
 b_t-b_0=-\Pi((A_t-1)b_t).
$$
Quantitative continuity followed by division by $t$ gives the [strong derivative](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchProjected.lean) in the energy space. It contains the correction $-\Pi(\dot A_0 b_0)$. There is no need to assume a smooth family of vacuum minimizers.

Now differentiate the pressure work against an independent wall-zero test $Z$. The [result](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchCompatibility.lean) equates the sheet work of the differentiated traction to the integrated second variation of the transported metric less the inner product of the two projected responses for $Y$ and $Z$. [Changing the gap lift](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchLift.lean) preserves the identity for every admissible lift. Testing along the motion gives the [diagonal equality](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchDiagonal.lean)
$$
 \operatorname{surfaceRate}(X,\operatorname{tr}X)
   =\operatorname{vacuumCost}(\operatorname{tr}X,T),
$$
where $\operatorname{tr}X$ denotes normal velocity and $T$ is the unique wall response. The left side only needs the values and divergence of $X$ on the face.

## Why a whole family of inequalities can miss this condition

Fix a twice continuously differentiable velocity with positive normal budget, the physical sign assumptions, and a collar. The [tuning theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchThreshold.lean) realizes the given boundary values with the left side of the equality exceeding the right by exactly any prescribed real number $r$. It changes the boundary divergence through the normal derivative.

* For $r>0$, the scalar lower bounds for **all** auxiliary lifts hold with slack at least $r$. An interval solution with these boundary values and divergence is impossible.
* For $r=0$, the diagonal equality is attained. There are still independent tests, higher compatibility conditions and the evolution itself to address.

The result rules out a specific sufficiency argument. It leaves open existence for a compatible class, and it does not contradict a conditional stability estimate along a solution.

## A test independent of material labels

Let $C(g)$ be the vacuum cost of the wall response to a liftable normal speed $g$. Polarize it by
$$
 {\cal C}(g,h)=\tfrac12(C(g+h)-C(g)-C(h)).
$$
For a given shell velocity $X$ whose normal component has a smooth lift, test ${\cal C}(\operatorname{tr}X,h)=\operatorname{surfaceRate}(X,h)$ at every normal trace $h$ of a $C^2$ field. [Polarization](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchPolarized.lean) proves that this is equivalent to the **full first derivative** of weak sheet balance for a $C^2$ wall-zero lift. In particular, the exterior extension of the velocity is no longer an unknown in the first-order test. Whether the resulting boundary operator produces smooth data compatible with the higher equations is a further question.

**Follow-up, 29 December 2026.** [N-529](circular-launch-density.md).
