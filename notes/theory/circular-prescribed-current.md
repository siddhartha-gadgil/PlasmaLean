# Absolute transfer on prescribed cuts and instantaneous control at positive width

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-491` |
| Title | Absolute transfer on prescribed cuts and instantaneous control at positive width |
| Kind | proof |
| Addresses | `G-1`, `G-2`, `G-7`, `Q-26` |
| Depends on | [N-483](circular-section-current.md), [N-488](circular-absolute-passage.md) |
| Dependency requirement | Canonical sharp current, the planar column limits and the local absolute-current comparison |
| Produces | Sharp charge budgets on every central offset and an instantaneous bound on every compact range of positive widths |
| Difficulty | Research. A peak can disappear in a time average. A spatial slice can disappear under weak convergence. |
| Status | Both budgets are verified in Lean. [N-492](circular-peak-current.md) proves the local estimate with positive scattering. |
| Lean evidence | [ten_second_prescribed](../../PlasmaLean/Design/CircularMovingGraphRelBandsDevice.lean), [Growing.snapshots](../../PlasmaLean/Design/CircularMovingGraphRelSnapshotsUniform.lean), [ten_second_ranges](../../PlasmaLean/Design/CircularMovingGraphRelPeaksDevice.lean), [ten_second_peak_of_narrow](../../PlasmaLean/Design/CircularMovingGraphRelPeaksReduction.lean) |
| Audit evidence | Circular and full declaration checks at [8c93374f](https://github.com/siddhartha-gadgil/PlasmaLean/tree/8c93374f), covering 56,772 and 121,353 project declarations respectively. |
| Last updated | 2026-12-29 |

## Two different budgets

Write $c$ for the numerical SI light speed, $I$ for the linked SI current of the winding and $j_z$ for the canonical sharp current through the half-plane at physical offset $z$. The current is the negative time derivative of the measured electric flux. The derivative representative is fixed by Lean's convention at points of nondifferentiability.

Fix a positive charge allowance $\gamma$ in seconds and a positive current fraction $\eta$. The [device theorem](../../PlasmaLean/Design/CircularMovingGraphRelPeaksDevice.lean) allows one choice of reference magnetic amplitude for both of the following conclusions in the ten-second model.

* At every **fixed** $|z|<c$, the [absolute charge estimate](../../PlasmaLean/Design/CircularMovingGraphRelBandsDevice.lean) is $\int_0^{10}|j_z(t)|\,dt<\gamma |I|$. In particular the estimate holds with any measurable time modulation of magnitude at most one. The offset can be chosen before the experiment. There is no common moving cut in this assertion.
* Prescribe any positive resolution floor $h_0\le1$ in model coordinates. At every $0\le t\le10$, every $|z|\le c$ and every $h_0\le h\le1$, integrate the absolute transverse current density over the slab of physical half-width $ch$ about $z$ and divide by $2ch$. This [instantaneous reading](../../PlasmaLean/Design/CircularMovingGraphRelPeaksRanges.lean) is less than $\eta |I|$.

One launch tolerance and one lower dilation threshold work throughout each such compact range. They may depend on its floor. The prepared class allows nonnegative angular coefficients. The [canonical construction](../../PlasmaLean/Design/CircularMovingGraphRelMeridianSharpPrepared.lean) supplies releases and keeps the early signals from [N-488](circular-absolute-passage.md).

## Covering the two pressure layers

Only the two physical layers contribute to the current up to null sets. The [covering argument](../../PlasmaLean/Design/CircularMovingGraphRelBandsSheets.lean) places patches along fixed curves on each interface. A point of a central slab in the layers belongs to patches for a set of parameters of length at least $1/\Lambda$, where $\Lambda$ is the dilation. Integration in the parameter therefore costs a single factor of $\Lambda$. This is the same growth as the linked current at fixed field amplitude.

The [local estimate](../../PlasmaLean/Design/CircularMovingGraphRelMeridionalClosing.lean) for absolute passage works at each base point for all sufficiently small widths. The threshold can vary over that curve. For any sequence of positive widths tending to zero, bound the excess over the target by the finite envelope of the fixed preparation. Dominated convergence in the curve parameter gives the [whole-slab estimate](../../PlasmaLean/Design/CircularMovingGraphRelBandsGeometric.lean) with a coefficient independent of the kinetic cutoff. A [diagonal argument](../../PlasmaLean/Design/CircularMovingGraphRelBandsUniform.lean) prevents a counterexample with dilation tending to infinity, launch error tending to zero and widths tending to zero at independent rates. The sharp trace estimate then follows by lower semicontinuity.

## How to remove the time average

Use the carrier count, the particle number weighted by the magnitude of each species charge in elementary charge units. Its local balance has no reaction source. For a patch of radius $R$ and half-width $h>0$, take a tangent vector $u$ with transverse component one and $\|u\|\le K$. The [packing](../../PlasmaLean/Design/CircularMovingGraphRelSnapshotsPacking.lean) consists of translates by $-3ih\,u$ for $i=0,\ldots,\lfloor 1/(3h)\rfloor$. They are disjoint and fit in the ball of radius $R+K$.

For a fixed interval $[s,t]\subset(0,10)$, take the difference of the two limiting prefix inventories. Each prefix is constant under tangential translation of the patch. This works even if the two prefix limits used different planar realizations. Every translate has the same limiting interval inventory. Their sum before taking limits is bounded by the ball inventory bound $C(R+K)$ times $t-s$. The [limiting interval inventory](../../PlasmaLean/Design/CircularMovingGraphRelSnapshotsPacked.lean) on one patch is consequently at most
$$
 3h(t-s)C(R+K).
$$

A smooth detector is one on the patch and supported on a patch of radius $R+1$ and half-width $2h$. The continuity equation and bounded speed give a uniform [Lipschitz bound in time](../../PlasmaLean/Design/CircularMovingGraphRelSnapshotsChange.lean) for its reading. The constant here may depend on $h$. Any persistent excess at a single time, even a pulse endpoint, would force a large average on a nearby fixed interior interval. Compact covers in time and offset give the [instantaneous stock bound](../../PlasmaLean/Design/CircularMovingGraphRelSnapshotsUniform.lean)
$$
 \int_{\text{translated patch}} \mathrm{carriers}(t,x)\,dx
 \ \le\ h\bigl(12 C(R+1+K)+2\bigr).
$$
The covering of the two pressure layers now applies to arbitrary sequences of times and offsets. Comparing neighboring widths extends the conclusion to [each compact range](../../PlasmaLean/Design/CircularMovingGraphRelPeaksCompact.lean).

## The zero-width reduction

[The reduction](../../PlasmaLean/Design/CircularMovingGraphRelPeaksReduction.lean) asks for the local inventory estimate on a sequence of shrinking widths when all six angular coefficients are positive. This implies the [same peak allowance](../../PlasmaLean/Design/CircularMovingGraphRelPeaksBudget.lean) for the flux derivative on each prescribed cut and for the kinetic current at almost every offset at each fixed time. The latter exceptional offsets may depend on the time. The absolute transfer estimate alone allows narrow spikes.

There are two independent estimates towards this question.

* The [backward Gaussian calculation](../../PlasmaLean/Design/CircularMovingGraphRelMeridianSharpHeatCancellation.lean) cancels the principal second derivative from angular diffusion. The [measured comparison](../../PlasmaLean/Design/CircularMovingGraphRelMeridianSharpHeatDuhamel.lean) costs $O(\sqrt{s})$ over a lag $s$, uniformly in final width, with a momentum gate and an acceleration bound. The [initial term](../../PlasmaLean/Design/CircularMovingGraphRelMeridianSharpHeatLaunch.lean) is controlled by the two inventories. The proof in [N-492](circular-peak-current.md) completes a comparison of the delayed packet with the broad stock and a bound on the omitted momenta.
* A uniform bound on the electric work along subluminal paths [propagates the momentum radius](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakMomentum.lean), with no magnetic strength in the bound. [The section theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakSharp.lean) uses it under an explicit amplitude condition. [The cone estimate](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakSensor.lean) and [planar subtraction](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakColumn.lean) are ingredients for proving a suitable work bound.

The winding, equilibrium and kinetic laws here are those of the specified model. The estimates do not supply a usable device size or establish that all local currents are small.

[N-492](circular-peak-current.md) proves the sharp peak estimate by the Gaussian method. [N-494](circular-unified-pulse.md) realizes it on the same solution as the protected field and all survey records within the stated launch class.
