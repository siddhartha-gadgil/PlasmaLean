# What motions can preserve the shape of a pressure surface?

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-533` |
| Title | What motions can preserve the shape of a pressure surface? |
| Kind | proof |
| Addresses | `G-4`, `G-8`, `Q-28` |
| Depends on | [N-529](circular-launch-density.md), [N-532](circular-common-winding.md) |
| Dependency requirement | Use exact vacuum work and launch acceleration with the same material labels |
| Produces | A realization of the finite outer pressure condition and a second-order restriction on congruent interface motions |
| Difficulty | Research. Control of the normal load under angular translations and recovery of motion from support planes. |
| Status | Proved near the equilibrium in the stated regularity classes. Determine whether a boundary motion satisfying these tests can solve the interior equation. |
| Lean evidence | [`LaunchTest.finite_response`](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFiniteUnique.lean), [`LaunchTest.collar_reduction`](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchBulkRealize.lean), [`LaunchTest.outer_hull_translation`](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchAlignmentBoundary.lean), [`LaunchTest.inner_visible_translation`](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchAlignmentVisible.lean), [`Quadratic.strict_pressure`](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticConvex.lean) |
| Audit evidence | Circular and full audits at [49a975a0be35c0e5d9d1e39b49f4dba35e344a24](https://github.com/siddhartha-gadgil/PlasmaLean/tree/49a975a0be35c0e5d9d1e39b49f4dba35e344a24) for 71,874 and 136,455 project declarations respectively. |
| Last updated | 2026-12-29 |

## Claims and evidence

The following results are compiled Lean theorems in the default library. The model assumptions and remaining questions are given with each result.

## Solving the boundary condition

Prescribe a sufficiently smooth motion of the outer surface, with the hypotheses of the smooth clock construction. The vacuum work has a density with three continuous derivatives jointly in time and in the two surface coordinates. The normal pressure equation then determines a unique positive continuous inverse Jacobian near the initial time. It is one initially and has the same three derivatives. The construction realizes this boundary density by an extension to a collar with prescribed transverse slip. The matching holds against the admissible vector tests.

What survives this construction is an interior momentum equation. Solving the scalar boundary problem for a prescribed surface path does not supply a motion solving that equation in the open shell.

## Testing shape preservation

Assume a nonlinear ideal solution exists on a right neighborhood of release. Suppose one observed interface stays congruent to its initial shape. The choice of an isometry at each time can be discontinuous. A single velocity $w$ occurs among the material points of this interface on every supporting plane. Its closed convex hull at time $t$ lies at Hausdorff distance $o(t^2)$ from the initial hull translated by $tw$.

Each interface satisfies this implication separately. The estimate extends to the surface itself when all continuous rotation groups preserving its hull also preserve the surface. A hull can hide a rotation of a nonconvex part. This qualification concerns geometry. Even exact shape preservation would still allow tangential motion of the plasma.

## A second pressure test

For a shell motion with three continuous derivatives, let $P$ denote the shell's total normal load in material coordinates, including the magnetic pressure, in the normalization of the boundary equation. Suppose the initial velocity on the outer surface is $x\mapsto kx+c$. Write $h$ for the normal component of its normal derivative in the shell. At each label on the positive-pressure branch,

$$
P(0)P''(0)-P'(0)^2\ \ge\
 P(0)\,\mu q\,\gamma\,(2k^2+h^2).
$$

Here $q$ is the shell pressure and $\gamma>1$ the adiabatic exponent. On a nontrivial connected time interval containing the launch and for $p\ge q>0$, some label gives a strictly positive left side whenever $(k,c)\ne 0$. This uses vanishing initial material acceleration throughout the shell, so it cannot be inferred from the surface pressure law alone.
