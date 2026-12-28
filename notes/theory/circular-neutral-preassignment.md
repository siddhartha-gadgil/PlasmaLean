# Fixing the neutral survey before launch

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-487` |
| Title | Fixing the neutral survey before launch |
| Kind | proof |
| Addresses | `G-2`, `G-7`, `G-8`, `Q-28` |
| Depends on | [N-479](circular-neutral-paths.md), [N-484](circular-neutral-survey.md) |
| Dependency requirement | A controlled device, cleared interior balls and a radial comparison solution for each homogeneous zone |
| Produces | One device with all-volume performance on all swept surveys and their admissible refinements for the full admissible neutral class |
| Difficulty | Research. An integrated discrepancy cannot give a relative estimate at arbitrarily small volume. |
| Status | Verified in Lean under the relative perturbation, neutrality and operating hypotheses |
| Lean evidence | [uniform_interior](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilitySupInterior.lean), [strong](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilitySupStrong.lean), [ten_second_neutral_unrestricted](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilitySupUniversal.lean), [ten_second_neutral_all_sweeps](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilitySupAllSweeps.lean) |
| Audit evidence | Circular and full declaration checks at [3ba7041f](https://github.com/siddhartha-gadgil/PlasmaLean/tree/3ba7041f), covering 55,303 and 119,884 project declarations respectively. |
| Last updated | 2026-12-29 |

## The change in quantifiers

[N-484](circular-neutral-survey.md) gave two ways to guarantee performance all the way down to arbitrarily small diagnostic volumes. One chose the smallest regions after seeing a solution. The other restricted the perturbation on a central ball. The new estimate removes both requirements.

For every sufficiently large dilation there are [plans](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilitySupUnrestricted.lean) with all their regions fixed before the perturbation is chosen. The allowed changes satisfy the original pointwise relative bound and local charge neutrality. The positive tolerance is chosen before the dilation. For each launch there is **one** complete run. For every measured trace of that run, **one** instrument system suffices for every such plan and every supplied safe plant. Logs can depend on the survey and the plant. The theorem keeps the energy balance, the power reserve and the transport and performance conclusions at every positive volume fraction. It permits perturbations at the centre.

## Why the local estimate closes

Take a ball of radius $J$ on which the reference launch is homogeneous and has the required geometric clearance. Its velocity profile evolves radially. The actual launch can vary in both position and momentum. The comparison runs inside the ball of radius $J-t$ in the model coordinates, since particle speed is at most one there.

Subtract the radial reference in the [retarded electric field](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilitySupDriven.lean). The spatial derivative of the localized mass probe integrates to zero. The remaining odd velocity contribution cancels against the radial profile. The tangential derivatives move to the probe and the angular term is estimated using its adjoint. These operations give a [field estimate](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilitySupElectric.lean) uniform in the approximation meshes. The backward kinetic estimate uses the cancellation of the magnetic force on a radial distribution.

Write $I$ for the initial phase discrepancy, $\epsilon$ for the spatial smoothing radius, and $n$ for an integer. If $J'\le J-2n\epsilon$, the [combined estimate](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilitySupInterior.lean) on the ball of radius $J'-t$ is
$$
  \max\{\|E\|_\infty,\|f-f_{\rm ref}\|_\infty\}
     \le Z\bigl(I+2^{-n}\bigr).
$$
Here the phase norm is essential, and $Z$ depends on the fixed kinetic and field bounds. It is independent of the approximation parameters, $n$, the radius and the launch error. This statement concerns the regularized pulse with the specified vanishing free electric signal.

## The smallest regions

Fix an observation radius $d$ with $d+10<J$. For each fixed $n$ the margin condition holds eventually as $\epsilon$ tends to zero. Pass to the measured trace, then let $n$ increase. If the relative launch error is $a$ and the launch ceiling is $A$, [the resulting estimate](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilitySupStrong.lean) at each $t\in[0,10]$ gives
$$
  |f(t,z,p)-f_{\rm ref}(t,p)|\le Z a A
$$
for almost every position $z$ in the ball and almost every species and momentum mark $p$. The exceptional set may depend on time. This argument passes the phase bound to the trace without assuming pointwise convergence of the electric field.

Integrating over the fixed momentum slots bounds the cell error. Integrating over a region of physical volume $V$ now costs at most a constant times $aV$. This factor of $V$ survives at every scale. [The performance argument](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilitySupPerformance.lean) combines the local estimate in the smallest planned regions with the earlier estimates in the larger ones. It proves all the required inventory inequalities without choosing the regions from the observed errors. The heating, reaction, sensing and plant assumptions remain those of the ten-second model.

## Keeping the original survey

The [stronger theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilitySupAllSweeps.lean) allows every original swept survey and every [admissible refinement](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityRefinement.lean) simultaneously. Such a refinement keeps the vessel and grid and agrees at all volume fractions above and including the resolution cut. Below that cut it still satisfies the survey axioms. Take a [finite cover](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilitySupSweepMean.lean) of the bounded region containing the smallest cuts by balls on which the interior estimate applies. At any fixed time there are only finitely many exceptional sets of positions to discard. This proves the estimate over any of the nested inner cuts, including the unchanged ones.

The hypothesis on the larger regions is still the swept survey condition. The proof does not give a uniform conclusion for arbitrary changes to the vessel or to the survey axioms.
