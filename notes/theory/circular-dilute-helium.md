# Counting fast helium in physical time

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-530` |
| Title | Counting fast helium in physical time |
| Kind | proof |
| Addresses | `G-2`, `G-7`, `G-8`, `Q-43` |
| Depends on | [N-522](circular-helium-martingales.md), [N-525](circular-dilute-equations.md), [N-527](circular-dilute-vessel.md) |
| Dependency requirement | The common six-slot kinetic record, nonnegative prescribed rates above the thresholds in the existence theorem and its tagged observation |
| Produces | One measured path law with the correct clock, work, density, conversion and counts |
| Difficulty | Research. Recovery of phase occupation and the conversion outlet under changes of clock and volume. |
| Status | Lean proves the paired martingales and the physical census at every time and cut. Attach each slowed particle to its thermal continuation. |
| Lean evidence | [`Dilute.controlled_helium`](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartPhysicalExistence.lean), [`Dilute.Sample.helium`](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartPhysicalSample.lean), [`Dilute.Sample.census`](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartTaggedCounted.lean), [`Dilute.Sample.tagged_paid`](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartTaggedSample.lean) |
| Audit evidence | Circular and full audits at [31f27910](https://github.com/siddhartha-gadgil/PlasmaLean/tree/31f27910) for 69,871 and 134,452 project declarations respectively. |
| Last updated | 2026-12-29 |

## Claims and evidence

The following results are compiled Lean theorems in the default library. The model assumptions and remaining questions are given with each result.

## From path laws to measurements

Let $\kappa=a^2$. Time and space increase by $\kappa$ and momentum is unchanged. Multiply the projected measure of fast trajectories by $\kappa^2$. On the enlarged position domain with the original momentum cap the live density with respect to physical volume and momentum at time $t$ is
$$
\kappa^{-1} f(t/\kappa,x/\kappa,p).
$$
Here $f$ is the undilated live density. The factor follows from the spatial Jacobian $\kappa^3$. The time stamp is the observation time throughout the life of each particle. Paths are continuous, their positions have the prescribed velocity, and the energy is absolutely continuous with derivative $q E\cdot v$ almost everywhere while live.

The smooth-probe generator law and the conversion count are martingales for the same history of phase observations. The angular coefficient is $\alpha_4/(\kappa |p|^3)$ and the conversion hazard is the original rate evaluated at the contracted coordinates and divided by $\kappa$. These are the coefficients of the model. There is no assertion of a Brownian driver recoverable from that filtration.

## Accounting for every conversion

Integrate the occupation measure in time. Weighting the resulting stock by its hazard gives exactly the distribution of the true conversion point, including the outgoing momentum. A trajectory surviving to the end goes into terminal stock. The live interval includes its right endpoint, so a converted trajectory leaves the count only at times strictly after conversion.

At any time, measured launches equal the live count plus integrated hazard stock strictly before that time. For each measured cut, classify trajectories by **where they were born**. The selected launches split into survivors and earlier conversions. Multiplication by the fusion energy gives precisely that cut's cumulative fusion term, even when the initial account includes a nonnegative photon debit. This is an identity of counting measures. It leaves open the construction of a single trajectory law joining every fast life to its subsequent thermal history.

**Follow-up, 29 December 2026.** [N-535](circular-diagnostic-comparison.md).
