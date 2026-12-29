# When the outer pressure surface must stay fixed

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-516` |
| Title | When the outer pressure surface must stay fixed |
| Kind | proof |
| Addresses | `G-4`, `G-8`, `Q-28` |
| Depends on | [N-510](circular-translating-contact.md), [N-512](circular-expanding-core.md) |
| Dependency requirement | An ideal solution through the reference configuration in a fixed perfectly conducting wall, with nonnegative permeability and ordered nonnegative pressures |
| Produces | A necessary pressure-work inequality for observed translations and dilations, plus a cost of the initial normal velocity for more general motion |
| Difficulty | Research. The outer vacuum can change its minimizing field and the material parametrization is unobservable. |
| Status | Rigidity holds for the stated shape and pressure conditions. Unrestricted motion is still open. |
| Lean evidence | [Outer traces](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterTrace.lean), [vacuum work](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterVacuumPower.lean), [observed bound](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterObservedObstruction.lean), [launch cost](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFloor.lean) |
| Audit evidence | Circular and full checks at [a09a5523](https://github.com/siddhartha-gadgil/PlasmaLean/tree/a09a5523) covering 66,845 circular and 131,426 total project declarations. |
| Last updated | 2026-12-29 |

## The observable obstruction

A moving inner sheet can leave the exterior unchanged. Moving the outer sheet requires work against the vacuum in the fixed vessel. Suppose that, throughout a compact interval through launch, we observe the shell surface as a set
$$
 \Sigma_t=(1+a_t)\Sigma_0+b_t,\qquad 1+a_t>0.
$$
Only the sets are specified. [Volume and first moments](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterRecover.lean) recover $d_t=(a_t,b_t)$ and give its time regularity. Tangential relabeling is free.

At $(1+a)x+b$ on the observed sheet let $\Delta$ be the pressure of the affine model based on the launch field at $x$, minus the actual shell pressure there. Use magnetic pressure units, so the gas contribution has the permeability factor. Write $P(t)=\int_{\Sigma_t}\Delta v_n\,dS$ for the signed mismatch power with the outward normal. There are $L,\delta>0$ such that, if $d_t\ne 0$, there is an $s\in(0,1)$ satisfying
$$
 L\min(\delta,\|d_t\|)^2\le 2tP(st).
$$
Consequently a matched pressure throughout the motion forces the observed sheet to stay fixed. This includes deformations of the labels whose pressures agree with the comparison, and [purely radial shell motion](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterRigidity.lean) near the sheet under the stricter jump assumptions. Fixing the outer set also fixes the physical vacuum field almost everywhere in the gap. The radial case gives stronger conclusions for derivatives on the sheet.

## Why a previous pressure discrepancy is necessary

The minimum vacuum energy depends on the domain and its conserved periods. Deforming the reference chart through an admissible history preserves the periods. The Piola formula converts the first variation to surface work and removes dependence on tangential velocity. For the comparison potential the resulting derivative is $2P$. The [strict quadratic lower bound](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterCoercive.lean) on the change in potential holds near zero displacement. Apply the mean value argument up to the first required displacement, truncating at the radius of validity when necessary.

## Beyond translations and dilations

Given an admissible twice differentiable extension of the initial normal motion, a [local chart](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFollow.lean) follows the actual surface, stays fixed near the wall and has first derivative differing from identity by $O(|t|)$. The comparison potential at launch increases by at least $Bt^2$ locally for each $B$ strictly below the stated boundary quadratic form. This is a lower bound for a comparison energy. A rigidity argument for arbitrary shapes must still control the work of the actual pressure.

The [initial velocity test](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchNecessary.lean) now gives a necessary condition without specifying the shape at any later time. Write $U$ for the initial material velocity, $V$ for any admissible $C^2$ extension of its normal component and $G$ for the shell field. The actual pressure derivative along the comparison is
$$
 \langle G,DU\,G+DG(V-U)\rangle-(|G|^2+\mu q\gamma)\operatorname{div}U .
$$
The term with $DG$ accounts for tangential relabeling. On a nontrivial connected interval through launch the quadratic boundary cost cannot exceed the response computed from these initial data. No acceleration enters this inequality.

[The exact first derivative](circular-launch-compatibility.md) rules out some velocities satisfying these inequalities with arbitrary slack.
