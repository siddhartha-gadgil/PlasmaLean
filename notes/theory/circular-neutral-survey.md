# How far in advance can the diagnostic regions be chosen?

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-484` |
| Title | How far in advance can the diagnostic regions be chosen? |
| Kind | proof |
| Addresses | `G-2`, `G-7`, `G-8`, `Q-28` |
| Depends on | [N-479](circular-neutral-paths.md), [N-482](circular-drift-transport.md) |
| Dependency requirement | The neutral stability estimates, radial reaction trajectories, measured heat and number signals, and the regular nested survey |
| Produces | Finite-pulse performance at every positive volume fraction, with adaptive cuts for the full admissible neutral class and preassigned cuts for a specified subclass |
| Difficulty | Research. Small total error in an integral gives little information on tiny control volumes. |
| Status | Verified in Lean with the order of choices below |
| Lean evidence | [ten_second_neutral_performance](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityAdaptive.lean), [ten_second_neutral_preassigned](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPreassigned.lean), [ten_second_neutral_centered](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityCentral.lean) |
| Audit evidence | Circular and full declaration checks at [8fbdf11d](https://github.com/siddhartha-gadgil/PlasmaLean/tree/8fbdf11d), covering 53,835 and 118,416 project declarations respectively. |
| Last updated | 2026-12-29 |

## The order of choices matters

On the ten-second device write $D=c\Lambda$ for physical length and $z$ for the fraction of occupied volume inside a diagnostic region. Set $z_*=D^{-1/4}$. A survey specifies a nested family $Z(z)$ of exact volumes, a vessel and a measurement grid. The swept family used in the construction has additional bounds on boundary regions.

For every sufficiently small relative perturbation of the launch satisfying the local neutrality condition in [N-479](circular-neutral-paths.md), we obtain a complete solution. Its time traces have the measured power and energy reserve of [N-482](circular-drift-transport.md) and absorbed gain above $16.398$. Both of the following results now give the [transport and performance predicates](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPerformance.lean) at **every** positive $z$.

| Permitted launch | When the regions are fixed |
| --- | --- |
| Full admissible neutral class | Choose the vessel, grid and all $Z(z)$ for $z\ge z_*$ before launch. After obtaining a time trace choose one nested refinement for $0<z<z_*$. |
| Common density decrease on one prescribed central ball, other admissible neutral changes outside | Choose the complete nested family before seeing any changes. |

The first refinement works for every time, the thermal stock, all three particle stocks and every supplied safe plant. It uses the completed trace. It gives no measurement protocol for deciding the smallest sets in advance. In both cases the diagnostics include core and edge bands. The [refinement lemma](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityRefinement.lean) preserves each band volume and confines every change to $Z(z_*)$. The comparison leaves room for that change by reserving a factor of four in the mean error.

## Simultaneously reducing four shortfalls

In the inner region form four [shortfall densities](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityShortfalls.lean). Each subtracts the measured value from the reference with half its allowed loss already removed. The quantities are heat, electron count, deuterium count and tritium count. The integrals over $Z(z_*)$ are strictly negative, uniformly in time. This [margin](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilitySafety.lean) permits a sequence of approximate subdivisions.

For a regular set, take a sufficiently fine grid and keep a union of cells. The [selection lemma](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityColor.lean) works for any fixed retained proportion. At a single time the contribution of a cell of side $r$ is $O(r^3)$ and there are $O(r^{-3})$ cells. The fourth moment of the centered discrepancy is $O(r^6)$. The time mesh has spacing $r^4$ and $O(r^{-4})$ samples. Interpolation costs $O(r)$ even with a time Lipschitz bound independent of the cell size. A sum over this mesh and the finitely many signals still leaves a successful choice. Including the constant one in the list controls the volume as well. The [partition](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPartition.lean) applies to combinations of the actual SI signals.

Repeat inside each retained set. Choose fixed $0<\alpha<\beta<1$ sufficiently close to one. Each step preserves strict negativity and the ratio of successive volumes lies in $[\alpha,\beta]$. The upper bound makes the volumes tend to zero. The lower bound controls the cost of [filling between consecutive regions](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityDeficit.lean), using only a uniform upper bound on shortfalls. We thus obtain regular nested regions of every intermediate volume and can [replace the lower part](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityChoose.lean) of the survey. A region selected by this argument can have many components. It need not be a magnetic surface.

## A survey fixed before the perturbation

The volume of $Z(z_*)$ grows beyond any fixed constant, even though its fractional volume tends to zero. The [preassigned plan](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPlanned.lean) uses a packing of balls inside this set. A partial union has controlled mean error from the bound on a single ball and the fraction of volume already filled. Large regions use the estimate on the entire set. The [smallest regions](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityCenterMean.lean) are all inside one central ball, where the proof needs a pointwise bound.

Use the domain of dependence of the homogeneous radial solution. The initial ball has radius 12 in the model coordinates, corresponding to twelve light-seconds. This is a fixed, very large physical radius. The reference need only agree with the changed launch on this ball. For example, let $a$ be the perturbation allowance and choose any $0\le d\le a$. Multiply the initial density there by $1-d$ for every species. The [density lemma](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityDensityPlateau.lean) provides an admissible radial reference in the original operating system. Away from the ball the allowed neutral variation is unrestricted within the perturbation class.

Why can the operating bounds be kept fixed? Each auxiliary radial trajectory has its own bounds. On the admissible sets the auxiliary and operating vector fields agree. Forward Euler steps preserve the moving constraints, and the first-order remainder is uniform on the compact packets. A [discrete Gronwall estimate](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityEuler.lean) then makes the distance to the closed constraint set zero. We do not have to choose a single enlarged set of auxiliary parameters for the continuum of launch densities.

The example $w'=(1-a)w$ changes the entire populated launch. There are also [successful launches](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityEscape.lean) violating the earlier protection condition for every sufficiently small positive amplitude. A single preassigned family for the full neutral class remains open. Any stronger conclusion will have to address the smallest control volumes, where an integrated error of fixed size need not be small compared with the inventory.
