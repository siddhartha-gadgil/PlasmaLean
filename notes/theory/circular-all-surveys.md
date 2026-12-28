# One neutral run for every admissible survey

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-490` |
| Title | One neutral run for every admissible survey |
| Kind | proof |
| Addresses | `G-2`, `G-7`, `Q-28` |
| Depends on | [N-487](circular-neutral-preassignment.md) |
| Dependency requirement | The uniform comparison in both homogeneous regions, the buffer axiom and the two physical layers |
| Produces | All-cut performance for every survey satisfying the original measurement requirements |
| Difficulty | Research. A diagnostic region can meet an interface in arbitrarily many pieces. |
| Status | Verified in Lean for the relative neutral launch class and the supplied safe plant model. |
| Lean evidence | [any_detector](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilitySupArea.lean), [any_latitude](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilitySupLatitude.lean), [ten_second_neutral_all_surveys](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilitySupAllSurveys.lean) |
| Audit evidence | Circular and full declaration checks at [8c93374f](https://github.com/siddhartha-gadgil/PlasmaLean/tree/8c93374f), covering 56,772 and 121,353 project declarations respectively. |
| Last updated | 2026-12-29 |

## Which regions have to be controlled?

In [N-487](circular-neutral-preassignment.md) the admissible diagnostic regions above the resolution cut belonged to a swept family. That allowed a uniform estimate near the boundaries of the detectors. It left a question about surveys with complicated boundaries, even when they satisfied every physical and measurement requirement.

The key is to estimate the discrepancy over the region itself. Let $O$ be the occupied outer core, $S$ the union of the two thickened pressure sheets, $Z$ a bounded measurable detector, and $g$ the nonnegative inventory discrepancy. Suppose that $g=1$ outside $O$, that $g\le K$ on $O$, and that $g\le\delta$ almost everywhere in $(Z\cap O)\setminus S$. Then
$$
 \int_Z g \le \delta |Z|+K\,|Z\cap S|+|Z\setminus O|.
$$
The [proof](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilitySupDetectors.lean) integrates the three indicator bounds. There is no surface measure of $\partial Z$.

## How this gives a relative estimate

Fix the desired accuracy in the two bulk regions. Uniform interior control there applies to every sufficiently small admissible relative perturbation. The two physical sheets have fixed thickness, so the middle term is at most $M(c\Lambda)^2$ for a common $M$ and sufficiently large dilation $\Lambda$. Here $c$ is the SI light speed. The exterior term is charged at its actual volume. The [result](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilitySupArea.lean) holds at every time, for every bounded measurable detector on which the discrepancy is integrable.

For cuts above the resolution fraction and the required measurement bands, the [survey estimates](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilitySupLatitude.lean) absorb the last two terms into the available relative allowance. For even smaller cuts the surface estimate alone would lose precision. The buffer axiom places them inside the protected inner region, where the pointwise estimate integrates to an error proportional to the cut volume itself.

## The order of choices

[SurveyPerformance](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilitySupSurveys.lean) gives the following order.

1. Fix the device, zones, kinetic settings and performance allowance. Choose a positive relative perturbation tolerance before taking the scale large.
2. At a sufficiently large scale the family of surveys is nonempty. The smallest resolved volume can exceed any prescribed finite threshold.
3. For each locally neutral change within tolerance choose a complete run. For each measured trace of that run choose one instrument system.
4. All admissible surveys and all supplied safe plants now work with that system. The logs can depend on both. Every positive cut retains the required performance bounds.

The [device theorem](../../PlasmaLean/Design/CircularMovingGraphRelBandsDevice.lean) also supplies prescribed sharp current budgets. Each result has its own release quantifiers. In particular the instrument system in the survey theorem is shared by every survey of the same measured trace. The theorem keeps the buffer, volume, wall and other survey axioms and removes the extra swept-family restriction.

[N-494](circular-unified-pulse.md) obtains all the survey and sharp current tests on one pointwise field for the original launch and every admissible change preserving the specified moments in the boundary layers.
