# Which pulse estimates are uniform over sensors and rates?

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-506` |
| Title | Which pulse estimates are uniform over sensors and rates? |
| Kind | proof |
| Addresses | `G-1`, `G-2`, `G-7`, `G-8`, `Q-26` |
| Depends on | [N-494](circular-unified-pulse.md), [N-502](circular-common-aperture.md) |
| Dependency requirement | A complete run with initial trace and the raw and measured kinetic equations |
| Produces | An a priori pulse estimate with constants chosen before the angular law, together with a separate survey estimate |
| Difficulty | Research. The construction uses rate-dependent solver bounds, while the error estimates can be more uniform. |
| Status | Lean proves the estimates for every run satisfying the stated equations and the existence theorem for the specified common sensor. |
| Lean evidence | [ten_second_uncut_readings](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakSensorDevice.lean), [uncut_estimate](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakUncutEstimate.lean), [guarantees](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakUncutFamily.lean) |
| Audit evidence | Circular and full checks at [33d263c4](https://github.com/siddhartha-gadgil/PlasmaLean/tree/33d263c4) covering 61,034 circular and 125,615 total project declarations. |
| Last updated | 2026-12-29 |

## Fixing the order of choices

[N-502](circular-common-aperture.md) constructs the common radial sensor. Its proof uses a cutoff for the existence argument. The following estimates use the complete raw law as well as the measured equations. The [transfer](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakUncutTransfer.lean) recovers the estimates on any history satisfying both, including admissible nonradial observations.

Choose a calibrated pair of profiles and a fixed solver threshold $L>P_0$. The [stability and gain theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakUncutAccuracy.lean) allows the following order.

1. Fix the profile and its energy parameters and the solver threshold.
2. Choose constants for the phase, cell, field and release estimates, a launch tolerance and a sufficiently large spatial scale.
3. Vary the spatial radii, the sensors and the measurable angular law within the stated class. No common upper bound on all six angular coefficients enters these a priori constants.

For every such complete run with the required launch trace the combined stability quantity is bounded by

$$
 K\Lambda^3 a^2+M\Lambda^2,
$$

where $a$ is the launch perturbation amplitude and $\Lambda$ the dilation. This separates the effect of the initial volume error from a term that grows like area. The same [estimate](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakUncutEstimate.lean) bounds the release error at each time and gives the two gain bounds under the specified hypotheses.

The [survey theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakUncutSurveys.lean) fixes a common measurement geometry. For that theorem the angular law and physical ceiling precede the survey tolerances. The [family statement](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakUncutFamily.lean) makes this difference in quantifiers explicit.

The result does not assert existence for all sensors or for every angular law at one fixed solver threshold. The positive-scattering condition for the continuous positive-time plane reading in [N-495](circular-pointwise-current.md) also remains distinct from the finite-width measurement.
