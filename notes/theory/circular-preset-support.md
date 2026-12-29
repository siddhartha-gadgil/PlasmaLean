# Momentum bounds chosen before field strength and detector width

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-498` |
| Title | Momentum bounds chosen before field strength and detector width |
| Kind | proof |
| Addresses | `G-1`, `G-2`, `G-7`, `G-8`, `Q-26` |
| Depends on | [N-474](circular-momentum-tail.md), [N-494](circular-unified-pulse.md), [N-495](circular-pointwise-current.md) |
| Dependency requirement | A common pair of zones, the free-wave estimate, bounds on the field jump and the closed support of the kinetic history |
| Produces | Uniform momentum support and all positive central widths, allowing even vanishing scattering coefficients |
| Difficulty | Research. The device depends on detector targets. A support bound chosen after the winding cannot justify a field choice made using that bound. |
| Status | Proved in Lean. Current continuity at every offset still uses positive charged-particle scattering. |
| Lean evidence | [universal_m7](../../PlasmaLean/Design/CircularMovingGraphRelAnnuliUniversal.lean), [ten_second_common_support](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakFixed.lean), [ten_second_preset](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakMatched.lean), [ten_second_nonnegative](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakNonnegative.lean) |
| Audit evidence | Circular and full checks at [a8426d7f](https://github.com/siddhartha-gadgil/PlasmaLean/tree/a8426d7f) covering 58,880 circular and 123,461 total project declarations. |
| Last updated | 2026-12-29 |

## What can be fixed first?

Fix positive period and wall tolerances. Choose a common preparation, bounds on geometry and a jump allowance. For any calibration in $[52000,52002]$ choose the two homogeneous zones. With positive permittivity and six nonnegative inverse-cube coefficients now fixed, there are a work bound and a momentum radius that can be used for the following choices.

* Prescribe the current and integrated transfer tolerances, a positive survey width and a lower bound on the magnetic amplitude.
* Choose the winding, then the requested accuracy and a sufficiently large dilation. The dilation threshold can depend on the winding.
* The same measured solution has the [common momentum support](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakMeasuredRates.lean), the earlier marked observations, survey conclusions and all positive model slab half-widths up to one.

For positive charged coefficients and any nonnegative neutron coefficient [the common-family statement](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakChargedFamily.lean) also allows a family of devices to be selected independently of the kinetic choices subject to the matching hypotheses there. In the more general [nonnegative theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakNonnegative.lean), the field threshold may depend on the kinetic bounds.

## Where the dependence was removed

The free electric wave sees surface jumps. An estimate based on separate patches for each torus could introduce an uncontrolled factor depending on the winding. The [annulus estimate](../../PlasmaLean/Design/CircularMovingGraphRelAnnuliUniversal.lean) gives one coefficient for every embedded torus and every fixed finite horizon, once the dilation exceeds a threshold depending on both. Together with a jump allowance chosen in advance, this separates the work bound from the final choice of winding. The work estimate controls the momentum support throughout the closed interval.

The [absolute current density bound](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakDensity.lean) uses this support. At a central plane the current lies in the pressure collars. The [plane estimate](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakPlanes.lean) integrates the density cap over the collar section at almost every offset. Integrating over the slab and dividing by its thickness cancels that thickness. The [resulting estimate](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakAllSlabs.lean) therefore holds for every permitted positive width. Only at this stage do we choose a field large enough for comparison with the linked current.

## A vanishing rate changes the trace statement

With all six coefficients allowed to vanish, every positive width is still covered. At any fixed observation time, including either endpoint, [narrowing a detector](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakOffsets.lean) recovers the kinetic reading for almost every offset. Countably many sample times can share an exceptional set. The transfer identity controls all intervals, and the canonical derivative convention of [N-492](circular-peak-current.md) gives a pointwise bound. Continuity at every prescribed offset is a separate question when a charged species has zero scattering. If only the neutron coefficient vanishes, [N-495](circular-pointwise-current.md) gives the joint continuous reading on positive pulse times.

These estimates leave the actual size of the required magnetic amplitude and dilation open.

[N-502](circular-common-aperture.md) chooses a single physical aperture and a common winding before all allowed profile pairs and all nonnegative scattering coefficients.
