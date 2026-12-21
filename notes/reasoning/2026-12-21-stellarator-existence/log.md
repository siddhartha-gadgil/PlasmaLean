# 21 December 2026

Compared the field and response statements to the physical target. Checked the nonlinear ODE, first variation, isolated returns, simple mirrors and action derivative in Lean 4.36.0. The dependency audit uses scripts/check_circular.lean. See N-circular-formal for reproduction.

Clean Lean 4.36.0 rebuild of the dependency closure for Construction.prescribe_change and the other four audit roots passed with warnings as errors. The targeted audit accepted 1,627 declarations in 82 project modules.

The clean build through maximum_action passed for 106 modules. Adding CircularBarrier to the same tree and rerunning scripts/check_circular.lean brought the closure to 107 modules and 1,829 declarations, all accepted.

The targeted Lean 4.36.0 build covered 117 project modules with warnings treated as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 1,935 project declarations. The full library was not rebuilt.

The targeted Lean 4.36.0 build covered 130 project modules with warnings treated as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 2,051 project declarations. The full library was not rebuilt.

The targeted Lean 4.36.0 build covered 154 project modules with warnings treated as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 2,233 project declarations. The full library was not rebuilt.

### 21 December 2026 — Finite-turn magnetic confinement

For every fixed $K>0$, [Lean verifies](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularFiniteTurns.lean) that sufficiently small magnetic field-line launches of transverse size $r>0$ stay between fixed positive multiples of $r$ throughout each turn with index $n\le K/r^2$. The admissible radius can shrink with $K$. This gives no duration in seconds for thermal ions or electrons.

The [rescaled return](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularAnnulus.lean) has a quadratic phase correction and cubic errors in phase and ellipse energy. On each compact annulus Lean bounds the errors after division by the cube of the scale, including derivatives through any prescribed finite order. The [proof map](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/notes/theory/circular-formalization.md) explains the remaining invariant-curve, particle and finite coil questions.

The targeted Lean 4.36.0 build covered 170 project modules with warnings treated as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 2,276 project declarations using only standard Lean axioms. The full library was not rebuilt.
