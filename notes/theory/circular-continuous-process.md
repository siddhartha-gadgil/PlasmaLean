# A continuous particle history with its conditional kinetic equation

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-496` |
| Title | A continuous particle history with its conditional kinetic equation |
| Kind | proof |
| Addresses | `G-2`, `G-7`, `G-8`, `Q-43` |
| Depends on | [N-493](circular-conditional-kernels.md), [N-494](circular-unified-pulse.md) |
| Dependency requirement | The single-interval causal kernels, source measures and kinetic balance on the measured pulse |
| Produces | A continuous position and momentum history with birth, removal and the full generator martingale |
| Difficulty | Research. The generator contains a potentially singular angular coefficient. Weak limits of conditional laws may add spurious occupation marks. |
| Status | Lean proves an actual continuous-time law with all prescribed phase marginals for each of the four observed species. |
| Lean evidence | [Record.kinetic_process](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingGridProcessRecord.lean), [Record.kinetic_ledger](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingGridDevice.lean), [Ledger.path_equation](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingGridPath.lean), [Ledger.continuous_paths](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingGridContinuous.lean), [Ledger.real_tensor](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingGridRealMart.lean) |
| Audit evidence | Circular and full checks at [a8426d7f](https://github.com/siddhartha-gadgil/PlasmaLean/tree/a8426d7f) covering 58,880 circular and 123,461 total project declarations. |
| Last updated | 2026-12-29 |

## The law on paths

Fix the measured ten-second run, one of the four observed species and its nonnegative angular coefficient. The input counts initial particles and later births. The output counts final survivors and earlier removals. Take the positive and negative parts of the source in phase space before projection. A trajectory has clock $\tau_t=\max\{b,\min(t,d)\}$, where $b,d$ are its birth and removal times. Outside $[b,d]$ it stays at its corresponding endpoint.

For almost every trajectory $Z_t=(\tau_t,X_t,P_t)$ the [support, clock and speed conditions](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingGridCausal.lean) hold at once for all real pulse times. Position and momentum are continuous, including at the lifetime endpoints. For each smooth tensor test $u$ in time, position and momentum the compensated reading
$$
 M^u_t=u(Z_t)-\int_{[0,t]\cap (b,d]}(\partial_s+\mathcal L_s)u(s,X_s,P_s)\,ds
$$
is a [martingale](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingGridRealMart.lean) for the filtration of available observations. Here $\mathcal L$ is the SI transport and angular scattering generator of the measured run. Its coefficients are evaluated along this very path. The almost-sure formula is simultaneous in $t$ for a fixed test. The underlying finite measure can have mass different from one.

## Recovering the path from finite schedules

1. [A fixed schedule](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingGridRecord.lean) can be handled by composing the conditional kernels. Two schedules considered independently need not give consistent laws.
2. The [joint rational law](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingGridDevice.lean) contains all rational observation times on one space. Its limit retains a mark recording the phase at the occupation time.
3. [Identify the marked phase](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingGridIdentified.lean) by comparing it to a nearby sampled phase. The squared difference has one more small time factor upon integration over a cell. Summable estimates along a refining sequence identify the phases almost everywhere. Given the history, the time measure is Lebesgue measure on its lifetime. The [generator equation](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingGridPath.lean) now tests against every bounded Borel function of the sampled past.
4. For an observation $u$ and an earlier value $a$, apply the generator to $(u-a)^4$. Every drift term has a factor $(u-a)^3$ and every quadratic variation term a factor $(u-a)^2$. [Stop at the first large excursion](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingGridStop.lean) on a finite schedule. The maximal bound over a mesh uses [integrated fourth-power generator costs](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingGridFourthLimit.lean), which vanish by dominated convergence. The proof uses integrability of the angular coefficient against the occupation measure.
5. The [modulus of continuity](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingGridModulus.lean) yields an almost surely uniformly continuous function on the dense set of observation times. Extend it by limits. Closedness of the speed and clock constraints gives their simultaneous extension. Right approximation of the past and an integrable majorant for compensated tests give the conditional expectation identity at real times.

## All the phase marginals

Take expectations in the real-time martingale equation and compare with the measured kinetic balance on the same interval. The occupation integrals agree. The endpoint test integrals therefore agree for every smooth tensor, including at irrational times. [Compact separation](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingGridDetermination.lean) gives equality of measures, with no new choice of a path law. Restricting the path measure to $b\le t\le d$ recovers the [living phase population](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingGridAllTimes.lean) at every prescribed real time. The [device process](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingGridProcessRecord.lean) has the measured source and removal laws and no auxiliary mark in its statement.

Existence of this law leaves uniqueness in law and a strong solution driven by a prescribed Brownian motion as separate questions.

[N-501](circular-angular-motion.md) gives the Lorentz impulse, the angular drift and the exact conditional covariance on these histories.
