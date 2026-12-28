# From velocity windows to complete measured paths

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-485` |
| Title | From velocity windows to complete measured paths |
| Kind | proof |
| Addresses | `G-2`, `G-7`, `G-8`, `Q-43` |
| Depends on | [N-479](circular-neutral-paths.md), [N-482](circular-drift-transport.md) |
| Dependency requirement | Spatial superposition with endpoints and the measured momentum equation for smooth weights |
| Produces | Complete spatial histories with exact endpoints, one-time phase marks, vector current and a sharp squared velocity error |
| Difficulty | Research. The windows create extra starts and stops. Their cancellation must preserve the full spatial laws. |
| Status | Verified in Lean for positive velocity resolution and convergence of the stated observables |
| Lean evidence | [glue](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossJoinTheorem.lean), [Record.joined](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossJoinRecord.lean), [Record.joined_limit](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossJoinLimit.lean), [Record.paired_limit](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossJoinPaired.lean) |
| Audit evidence | Circular and full declaration checks at [8fbdf11d](https://github.com/siddhartha-gadgil/PlasmaLean/tree/8fbdf11d), covering 53,835 and 118,416 project declarations respectively. |
| Last updated | 2026-12-29 |

## Where the extra action comes from

The drift representation in [N-482](circular-drift-transport.md) assigns almost every path the local mean velocity of its channel. A channel with a spread of momenta has more mean squared speed than its drift has squared speed. Thus attaching an independent momentum to a drift path generally gives the wrong derivative.

Take one of the four measured channels with any smooth nonnegative momentum weight. Write $v(m)$ for the transport velocity of a species and momentum mark $m$. Given $\delta>0$, cover the compact velocity ball by finitely many windows of radius $\delta$. Use a [smooth partition](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossWindowsPartition.lean) pulled back by $v$. Each weighted piece has a continuity law with a signed source, hence a spatial path representation with its own local mean velocity. In that window both the sampled velocity and the mean are within $\delta$ of its center. The conditional variance is at most $\delta^2$, by comparing squared error about the mean with squared error about the center.

## Why pieces can be joined

Splitting the source introduces artificial starts and stops. For contributions $a_i$ at a spacetime point,
$$
 \sum_i(a_i)_+ - \Big(\sum_i a_i\Big)_+
 = \sum_i(-a_i)_+ - \Big(-\sum_i a_i\Big)_+ \ge 0 .
$$
The two excesses give [the same measure](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossWindowsEndpoints.lean) on spacetime. Write the aggregate segment measure as $\mu$, the start and end maps as $s,e$, and the actual initial, final and common exchange measures as $\alpha,\beta,\chi$. Then
$$
 s_*\mu=\alpha+\chi,\qquad e_*\mu=\beta+\chi .
$$

The [joining theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossJoinTheorem.lean) applies to any finite segment law on a nonempty standard Borel space with the stated measurable endpoint data and a strictly increasing time coordinate. There is no lower bound on segment duration. Mark the terminal mass according to its two summands and condition a segment with this mark on its starting point. Start with $\alpha$ and continue from the end of each segment marked for exchange.

The sum of the measures reaching successive stages is bounded by $\alpha+\chi$. The unused remainder would be stationary for the continuation rule. Such a finite remainder [must vanish](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossJoinOrder.lean). A stationary step would have equal time distributions before and after it, yet a strictly later time after it. One of the countably many rational thresholds would separate these times on a set of positive measure. Thus the sum [exhausts](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossJoinExhaust.lean) $\alpha+\chi$. The law on nonempty finite lists has endpoint measures $\alpha,\beta$ and, counting all visits with multiplicity, recovers $\mu$. Every additive segment observable is retained.

## Coupling derivatives and measured momenta

The resulting [complete histories](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossJoinRecord.lean) have the original channel stocks at every fixed time and the same start and stop measures. The internal exchanges have no atom at a specified time. The [vector current](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossJoinVector.lean) is represented by the derivatives of the joined paths.

A single measurable kernel on live time and history gives a probability distribution of species and momentum almost everywhere. Sampling with this kernel gives the measured phase stock at each specified time. The coupling in spacetime has exactly the measured phase law on one side and the trajectory velocity law on the other. It pairs the same time and position. Write $U$ for the path derivative, $V$ for the sampled velocity, $\pi_\delta$ for their coupling and $M$ for its mass. Then
$$
 \|U-V\|\le 2\delta \quad\pi_\delta\text{-almost everywhere},
 \qquad
 \int\|U-V\|^2\,d\pi_\delta
 = \int\|V\|^2\,d\pi_\delta-\int\|U\|^2\,d\pi_\delta
 \le \delta^2 M.
$$
The [equality](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossJoinCost.lean) follows because the conditional mean velocity given live time and history is the derivative. The final inequality uses the window variance bound. This action is the integrated squared **transport speed** of the weighted channel. It has no relativistic kinetic energy factor.

## What converges

Along every positive sequence $\delta_n\to0$ we can choose covers simultaneously for all four channels. For each channel and smooth nonnegative weight, [the action](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossJoinPaired.lean) converges to the measured second moment of velocity and the integrated squared discrepancy tends to zero. The underlying history measure may change at every refinement. Even uniform convergence of spatial paths would not by itself control their derivatives.

The kernel determines one-time momentum observations. It does not give the joint law of momentum during two successive observations or the scattering generator of a stochastic particle. A construction in phase space must also account for creation and removal of the measured particles.

[N-486](circular-microscopic-paths.md) refines each velocity partition and constructs one path law with an exact momentum process and the correct phase distribution. The scattering generator still requires a separate argument.
