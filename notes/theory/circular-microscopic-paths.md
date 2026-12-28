# One momentum process on complete spatial paths

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-486` |
| Title | One momentum process on complete spatial paths |
| Kind | proof |
| Addresses | `G-2`, `G-7`, `G-8`, `Q-43` |
| Depends on | [N-482](circular-drift-transport.md), [N-485](circular-velocity-windows.md) |
| Dependency requirement | The measured kinetic distribution, the spatial laws with signed transfer, and the finite velocity partitions |
| Produces | A joint law on paths with exact phase occupation and one common set of times for every Borel observation |
| Difficulty | Research. Fine spatial zigzags can disappear under uniform convergence of paths. Their derivatives need separate control. |
| Status | Verified in Lean for each measured species and smooth nonnegative weight |
| Lean evidence | [Sequence.identity](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeIdentity.lean), [microscopic_paths](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeMicroscopic.lean), [simultaneous_paths](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeSimultaneous.lean) |
| Audit evidence | Circular and full declaration checks at [3ba7041f](https://github.com/siddhartha-gadgil/PlasmaLean/tree/3ba7041f), covering 55,303 and 119,884 project declarations respectively. |
| Last updated | 2026-12-29 |

## What one law recovers

Fix a measured record, a physical species $i$ and a smooth nonnegative function $h$ of momentum. Weight the measured distribution by $h$. Choosing $h=1$ retains the entire species. There is one finite measure on histories with a starting time, a stopping time and a causal spatial path $X$. Almost all durations are positive. The starting and stopping measures remain the prescribed spatial ones. At every time the distribution of live positions is the measured spatial stock.

There is a jointly Borel momentum $p(X,t)$ on these same histories. For almost every history,
$$
  \frac{dX}{dt}=v_i(p(X,t))
$$
at almost every live time, with the physical relativistic velocity. Push the live time and history measure forward by $(t,X)\mapsto(t,X(t),i,p(X,t))$. The result is exactly the measured weighted phase distribution integrated over time. There is no velocity resolution parameter left in the conclusion.

## Why derivatives survive this limit

A uniformly converging sequence of sawtooth paths can alternate velocities $+1$ and $-1$ and converge to a constant. Even bounded speed and exact position convergence can lose every bit of kinetic action. The obstruction in [N-482](circular-drift-transport.md) concerned paths that follow the local mean velocity.

[Refine the velocity partition inside each previous piece](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeDepth.lean). At a fixed coarse level $k$, descendants have a common error estimate. Let $F$ be a bounded test with velocity Lipschitz constant $L_F$, let $M$ be the total live time counted with the path measure, and let $B_k$ be the endpoint budget at that level. At chord duration $s>0$, the error is bounded by
$$
  2L_F\delta_k M + 2\|F\|_\infty s B_k.
$$
The first term accounts for the velocity diameter within a piece. The second pays for chords that cross an endpoint. The crucial fact is that $B_k$ is finite and independent of the later depth. There is no uniform estimate in $k$ in this argument.

Use [compactness](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCluster.lean) to take the limit in depth, keeping the chord duration and coarse level fixed. Then let $s$ tend to zero at that same level. Differentiation of Lipschitz trajectories removes the second term. Now let $k$ increase. The first term vanishes by [the identity for velocity tests](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeIdentity.lean). Equality extends to [Borel sets](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeBorel.lean). For a fixed species the physical velocity determines momentum, so [a measurable inverse](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeMomentum.lean) recovers the mark.

## Which times and which tests?

The [slice argument](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeBox.lean) first integrates against every measurable set of times. Use a [countable generating family](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCountable.lean) of phase observations to obtain a common set of good times. At each such time equality holds for all Borel sets of positions and marks. The same times give the velocity distribution from actual path derivatives. The exceptional set may depend on the record, species and weight.

Thus the theorem realizes a momentum process across time with all the required one-time laws almost everywhere. The kinetic equation fixes one-time distributions and their evolution. It leaves a separate question about the conditional increments along each history. The construction has yet to realize the specified acceleration and angular scattering generator in that stronger sense. It also leaves open compatibility of the paths chosen for different weights.

[N-489](circular-all-time-histories.md) recovers a bounded càdlàg momentum, every prescribed time slice and the expected generator identity. It also proves a conditional balance for an abstract interval.
