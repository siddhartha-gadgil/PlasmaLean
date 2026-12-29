# A whole-vessel comparison over ten seconds

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-517` |
| Title | A whole-vessel comparison over ten seconds |
| Kind | proof |
| Addresses | `G-1`, `G-4`, `G-7`, `G-8`, `Q-28`, `Q-43` |
| Depends on | [N-494](circular-unified-pulse.md), [N-513](circular-spatial-duration.md), [N-514](circular-moving-comparison.md) |
| Dependency requirement | A reference device with ideal and measured operating families and positive launch densities |
| Produces | Magnetic and material stress bounds averaged over all plasma regions and the vacuum gap at each physical time |
| Difficulty | Research. The sheet moves a finite distance and the fields have jumps. |
| Status | Lean verifies a mean square comparison on any constructed device. It does not identify the evolutions. |
| Lean evidence | [Marked plans](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionScaleComparisonMarked.lean), [scaled theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionScaleComparisonScaled.lean), [any device](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionScaleComparisonAnyDevice.lean) |
| Audit evidence | Circular and full checks at [a09a5523](https://github.com/siddhartha-gadgil/PlasmaLean/tree/a09a5523) covering 66,845 circular and 131,426 total project declarations. |
| Last updated | 2026-12-29 |

## Keeping the same length and time

Choose a reference device, initial mass densities and positive energy and displacement allowances. Fix any sufficiently small nonzero signed radial speed $k$ before choosing the physical length $L=c_{\rm light}\Lambda$. For the ideal motion use
$$
 P_t^L(z)=L P_{t/L}(z/L), \qquad 0\le t\le 10 .
$$
Use the actual measured pulse at the same length on the same vessel $LW$, launched with the same pressure-balanced fields. The [common window](circular-moving-comparison.md) contains both marked tori. The present comparison also covers the remainder of the two zones and the gap. It concerns the magnetic field in physical units and the charged material stress.

## Two error scales

For either quantity $Y$ there is a constant $C_Y$, independent of length and time, with
$$
 L^{-3}\int_{LW}\|Y_{\rm ideal}(t,z)-Y_{\rm measured}(t,z)\|^2\,dz
 \le C_Y/L .
$$
The square root of this mean square bound is of order $L^{-1/2}$. The normalization is $L^3$, so using the actual volume of $LW$ only changes the constant. One may see the dominant term by splitting the ideal comparison to launch into two parts.

* A bounded displacement can move points across a jump. A collar of fixed physical thickness around the dilated sheet has volume $O(L^2)$. On this collar bounded values suffice.
* Away from the sheets the change in the reference coordinate is $O(1/L)$, and the field and stress are smooth on their respective pieces. The stationary ideal gap contributes no change.

The measured estimates relative to launch come from the same record. Squaring the triangle inequality combines the bounds. The marked-plan result is uniform over the indicated perturbations. The arbitrary-device version needs no selection for a small current and allows every nonnegative scattering vector, including zero, on the standard operating record.

## A test for exact agreement

The core pressure in the protected window is $p(1+kt/L)^{-4}$ on the ideal motion and $p$ on the measured motion. For each finite length, positive time and nonzero speed, equality fails. The mean square estimate therefore gives no exact self-consistent moving solution.
