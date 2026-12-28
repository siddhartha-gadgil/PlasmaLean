# Continuous kinetic current at every positive pulse time

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-495` |
| Title | Continuous kinetic current at every positive pulse time |
| Kind | proof |
| Addresses | `G-1`, `G-2`, `G-7`, `Q-26` |
| Depends on | [N-492](circular-peak-current.md), [N-494](circular-unified-pulse.md) |
| Dependency requirement | The signed kinetic equation, the sharp transfer law and positive scattering of the charged species |
| Produces | A single joint representative in offset and positive time, with exact current and charge identities on all central cuts |
| Difficulty | Research. A fixed-time kinetic coarea density alone only specifies a function up to a null set of offsets. |
| Status | Proved in Lean. The trace argument does not require a positive neutron coefficient. |
| Lean evidence | [ContinuousSections](../../PlasmaLean/Design/CircularMovingGraphRelMeridianSharpHeatTraceSections.lean), [ContinuousSections.derivative](../../PlasmaLean/Design/CircularMovingGraphRelMeridianSharpHeatTraceDerivative.lean), [PointReadings](../../PlasmaLean/Design/CircularMovingGraphRelUnifiedPoint.lean), [charged_sections](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakChargedSections.lean) |
| Audit evidence | Circular and full checks at [a8426d7f](https://github.com/siddhartha-gadgil/PlasmaLean/tree/a8426d7f) covering 58,880 circular and 123,461 total project declarations. |
| Last updated | 2026-12-29 |

## A detector at a prescribed offset

Let $j(t,z)$ be the signed SI current per section obtained by integrating the phase flow over the section at offset $z$. As a density in $z$ it may be changed on null sets. For every $0<t\le 10$ and every real $z$ the limit
$$
 I(t,z)=\lim_{h\downarrow 0}\frac{1}{2h}\int_{z-h}^{z+h}j(t,s)\,ds
$$
exists. It is jointly continuous on $(0,10]\times\mathbb R$ and represents the kinetic density almost everywhere in $z$ for every such $t$. This gives a reading at a fixed detector even if the detector belongs to an exceptional set for a particular representative.

For each central section $|z|<c$, the electric displacement flux $\Phi_z$ satisfies
$$
 \Phi_z(t)-\Phi_z(u)=\int_t^u I(s,z)\,ds,\qquad 0\le t,u\le 10.
$$
At interior times the ordinary derivative is $-I(t,z)$. At ten seconds this is the left derivative. The [point reading](../../PlasmaLean/Design/CircularMovingGraphRelUnifiedPoint.lean) obeys a common peak bound strictly below the requested fraction of the linked winding current throughout $(0,10]$. Intervals may include launch. No continuity limit of $I$ at launch is required.

## How the exceptional offsets disappear

First measure with a Gaussian transverse profile. A [signed comparison](../../PlasmaLean/Design/CircularMovingGraphRelMeridianSharpHeatTraceComparison.lean) for the nonlinear equation bounds the change of a transported probe over a last interval of length $s\le 1$ by $C\sqrt{s}$. The estimate is uniform in the final width and the offset. It uses [cancellation with the angular diffusion operator](../../PlasmaLean/Design/CircularMovingGraphRelMeridianSharpHeatTraceMixed.lean) while retaining the Lorentz and reaction terms.

On a time window separated from zero one can choose $s$ first. For this positive interval the earlier probe gives a continuous approximation independent of sufficiently small detector widths. The [uniform approximation criterion](../../PlasmaLean/Design/CircularMovingGraphRelMeridianSharpHeatTraceLimit.lean) produces a jointly continuous limiting field. [Returning to SI units](../../PlasmaLean/Design/CircularMovingGraphRelMeridianSharpHeatTraceRestored.lean) and identifying the Gaussian limit with the coarea density almost everywhere determines every centered mean. A centered mean of a continuous representative converges at **every** center.

Finally [pass to zero width in the time integral](../../PlasmaLean/Design/CircularMovingGraphRelMeridianSharpHeatTraceTransfer.lean) on positive-time windows. The existing sharp transfer law takes the identity to launch. The [fundamental theorem of calculus](../../PlasmaLean/Design/CircularMovingGraphRelMeridianSharpHeatTraceDerivative.lean) then identifies the derivative at every positive interior time and the one-sided endpoint. The bound at ten follows by continuity from the left.

## Which species need diffusion?

Neutrons make no direct contribution to this signed current. The [charged-species theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakChargedSections.lean) requires positive coefficients only for the five charged species. For vanishing charged coefficients, [N-498](circular-preset-support.md) gives bounds on arbitrarily narrow slabs and almost-everywhere trace statements, with weaker pointwise conclusions.
