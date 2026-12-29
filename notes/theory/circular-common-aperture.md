# A common physical sensor and winding for all calibrated profiles

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-502` |
| Title | A common physical sensor and winding for all calibrated profiles |
| Kind | proof |
| Addresses | `G-1`, `G-2`, `G-7`, `G-8`, `Q-26` |
| Depends on | [N-494](circular-unified-pulse.md), [N-495](circular-pointwise-current.md), [N-498](circular-preset-support.md) |
| Dependency requirement | A uniform kinetic ceiling, work estimate and support radius, followed by reindexing of regularized runs |
| Produces | A physical radial sensor and a device shared by every calibrated pair and all nonnegative angular coefficients |
| Difficulty | Research. The auxiliary cutoff can increase with scattering, so the physical sensor has to be separated from it. |
| Status | Proved in Lean for the calibrated finite model, with the solver cutoff and the dilation allowed to depend on later choices. |
| Lean evidence | [ten_second_all_zones](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakZoneDevice.lean), [ten_second_common_family](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakCommonFamily.lean), [RateReadings.reindex](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakApertureReindex.lean), [ten_second_fixed_aperture](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakApertureDevice.lean) |
| Audit evidence | Circular and full checks at [07a35bb8](https://github.com/siddhartha-gadgil/PlasmaLean/tree/07a35bb8) covering 60,052 circular and 124,633 total project declarations. |
| Last updated | 2026-12-29 |

## The order of choices

The [measured family](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakApertureDevice.lean) works with a single physical momentum sensor. The following quantifiers distinguish that result from a selection of instruments after the experiment.

1. Fix the positive period and wall tolerances. Choose the common preparation and bounds on the geometry, the jump, the kinetic inventory, launch momenta and their growth.
2. For a given positive permittivity choose the work bound $X$ and the physical support radius $A$. Fix the radial sensor at $D=\max(A,A_{\rm collision}+7000)$ in the normalization of the collision model.
3. For the requested positive current tolerance, observation time and width, choose the winding above any prescribed lower bound on its amplitude. The same device handles all allowed calibrations, both profile histories and all six nonnegative angular coefficients, including simultaneous zero.
4. One spatial radius works for the family. Give any finite upper bound on the scattering coefficients. All sufficiently large auxiliary momentum cutoffs work for that box, before choosing a particular pair of profiles and the coefficients in the box. Subsequent choices still include the accuracy, launch tolerance and physical dilation.

In particular there is no claim of a single finite solver cutoff or a single dilation working across an unbounded parameter set.

## Uniform control of the source

The [inventory estimate](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakZoneCover.lean) uses fuel monotonicity, absence of positive growth outside the product and reset radii, and a common source bound. This gives the support and work estimates before choosing the calibration in $[52000,52002]$. At a fixed scale the nominal launch also [agrees in the phase and field spaces](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakCommonLaunch.lean) across the family.

## Why the detector can be fixed

If the detector covers the support and the fixed collision threshold, the measured moments depend only on values where the distributions live. The [aperture identity](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakApertureMeter.lean) holds for the limiting solution and all sufficiently late extracted regularizations. The [reindexing](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakApertureReindex.lean) uses one such tail before varying the detector. This keeps the original initial data and fields, the measured system and the full ten seconds of the selected histories. The [resulting family](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakApertureFamily.lean) has the physical sensor in the measured witness itself.

A fixed radial sensor does not change the spatial plane limit. [N-495](circular-pointwise-current.md) gives the continuous reading on each central plane at positive times when the charged species scatter. [N-498](circular-preset-support.md) covers every positive width with zero scattering as well. The engineering scale and physical source model remain separate issues.

[N-506](circular-observation-uniform.md) distinguishes estimates uniform over all admissible measurements from existence of the measured witness.
