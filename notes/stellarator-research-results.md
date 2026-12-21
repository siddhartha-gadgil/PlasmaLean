# Three stellarator research streams and a combined construction

21 December 2026 · [Original research directions](stellarator-research-directions.md) · [Research commit 2291edc](https://github.com/siddhartha-gadgil/PlasmaLean/commit/2291edc)

All three research streams have reached substantive mathematical conclusions. The agents worked in parallel, and their results led to a combined construction.

**The most promising result is a proposed vacuum stellarator construction that simultaneously supports twisted magnetic surfaces and a stable region of trapped particles.**

## Results

| Research stream | Conclusion |
|---|---|
| **A. Rigidity** | A uniform positive quasisymmetry defect under bounded coil geometry, current, clearance and finite winding assumptions. |
| **B. Selective confinement** | An exact smooth construction, an obstruction to its physical realization, and a replacement vacuum construction with controllable bounce action. |
| **C. Coil realization** | A two-surface construction giving exponential approximation by closed modular coils, with explicit error estimates. |

## The combined construction

The central idea is to control successive properties using different degrees of a harmonic polynomial.

| Degree | Property controlled |
|---|---|
| 2 | Rotational transform and first-order bounce-action cancellation |
| 3 | Definite bounce-action Hessian |
| 4 | Magnetic twist |
| 5 | Trapped-particle dynamical twist |

The degrees refer to the leading transverse terms about the circular axis. The Cartesian polynomial realizing those terms can have higher degree.

This leads to an informal existence argument for a positive-volume trapped population, potentially confined indefinitely in the idealized collisionless guiding-centre model.

An independent [interval calculation](../scripts/check_circular_action.py) also brackets a first-order cancellation in a concrete low-frequency example.

## Lean formalization update

[Proof map and remaining obligations](theory/circular-formalization.md) · [Main theorem](../PlasmaLean/Design/CircularTarget.lean)

The circular vacuum field, periodic axis, nonresonant linearized equation and integral control selection compile in Lean. Physical return-map twist and confinement remain open. The first-response cancellation now has a proof independent of the numerical bracket.

## Verification status at the original research commit

- **Lean** — The new [action-error and finite-bounce inequalities](../PlasmaLean/Theory/Kinetic/RobustMirrorFaces.lean) compile. The targeted axiom audit passed.
- **Mathematics** — The combined existence argument remains informal and requires further verification.
- **Physics** — Practical coil currents, achievable confinement volume, thermal population fraction, finite-pressure equilibrium and energy production remain open.

## Research files

- [Combined construction and proof](theory/circular-island.md)
- [Rigidity obstruction](theory/rigidity-coil-gap.md)
- [Selective omnigeneity](theory/selective-well-construction.md)
- [Bounce-action cancellation](theory/fast-rotation-action.md)
- [Long-time confinement](theory/bounce-map-log.md)
- [Closed-coil realization](theory/closed-coil-realization.md)

**Assessment.** The combined construction deserves priority for rigorous independent scrutiny. Its most important unresolved question is whether the theoretically positive confinement region can be made physically substantial.

## Independent review of the combined construction

The [independent review](theory/circular-island-independent-review.md) found no fatal obstruction to local existence under the stated model assumptions. It supplies two clarifications needed for the argument. The invariant-curve theorem requires consistent angular units and an intersection property. The passage from quartic twist at the critical point to twist on a surrounding annulus requires derivative control. The review includes both arguments and leaves physical sizes and thresholds open.
