# A single signed current bound for a continuum of intervals

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-524` |
| Title | A single signed current bound for a continuum of intervals |
| Kind | proof |
| Addresses | `G-1`, `G-2`, `G-7`, `G-8`, `Q-43` |
| Depends on | [N-519](circular-angular-relaxation.md) |
| Dependency requirement | The ten-second record with the unperturbed launch and freely chosen large angular diffusion strengths |
| Produces | Simultaneous control of every signed meridional average in a prescribed range above a chosen minimum width |
| Difficulty | Research. Sharp endpoints cannot be inserted into a weak equation for smooth probes. |
| Status | The estimate is in amperes relative to winding current. A single plane and unsigned current remain open. |
| Lean evidence | [Small neighborhoods](../../PlasmaLean/Design/CircularMovingGraphRelSpatialRelaxThin.lean), [intervals](../../PlasmaLean/Design/CircularMovingGraphRelSpatialRelaxIntervals.lean), [mean](../../PlasmaLean/Design/CircularMovingGraphRelSpatialRelaxMean.lean), [simultaneous theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpatialRelaxAll.lean) |
| Audit evidence | Circular and full checks at [e9bd65c9](https://github.com/siddhartha-gadgil/PlasmaLean/tree/e9bd65c9) covering 68,436 circular and 133,017 total project declarations. |
| Last updated | 2026-12-29 |

## What is measured

Fix the device, the two homogeneous core states and a positive permittivity. Write $D=c_{\rm light}\Lambda$ for length scale, $I(t,y)$ for signed conduction current through the meridional plane of physical offset $y$, and $I_{\rm link}$ for the linked winding current. There is a positive range $H$ of normalized offsets. Choose any minimum half-width $0<h\le H$ and any $\delta>0$. The [six thresholds](../../PlasmaLean/Design/CircularMovingGraphRelSpatialRelaxAll.lean) for angular scattering can be chosen before specifying the final size and measurement tolerances. At or above them one gets a run for which
$$
 \left|\frac1{D(b-a)}
   \int_{Da}^{Db} I(t,y)\,dy\right| < \delta |I_{\rm link}|
$$
for every $0\le t\le 10$, $|a|,|b|\le H$, $b-a\ge 2h$, on that same run. The numerator is a signed integral. For the centered intervals the [balance law](../../PlasmaLean/Design/CircularMovingGraphRelSpatialRelaxScan.lean) identifies its mean integrated in time with the drop in the corresponding displacement reading.

## Uniform control at an endpoint

In coordinates normal to the release surface the offset is transverse to an angular coordinate near the central cut. Thus each relevant offset level has measure zero in the parameter domain. Continuity and compactness make the volume of a narrow neighborhood tend to zero uniformly in the choice of offset. The argument has to include both sides of each of the two pressure jumps.

Replace each endpoint by a smooth transition with a common width. The comparison estimate and Cauchy–Schwarz bound the error by the square root of the small volume factor times a uniform energy bound. Once the width is fixed, all translated transitions share a derivative bound. Apply [angular relaxation](circular-angular-relaxation.md) uniformly to these probes. Finally divide the unnormalized estimate by $b-a\ge 2h$.

This order of choices matters. The threshold can diverge as $h$ decreases. A limit on one plane would require another uniform estimate. Even a vanishing signed current could conceal counter-streaming populations. Physical scattering coefficients and the required experimental resolution have yet to be justified together.

**Follow-up, 29 December 2026.** [N-527](circular-dilute-vessel.md).
