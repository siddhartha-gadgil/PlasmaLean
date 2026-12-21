# 21 December 2026

Compared the field and response statements to the physical target. Checked the nonlinear ODE, first variation, isolated returns, simple mirrors and action derivative in Lean 4.36.0. The dependency audit uses scripts/check_circular.lean. See N-circular-formal for reproduction.

Clean Lean 4.36.0 rebuild of the dependency closure for Construction.prescribe_change and the other four audit roots passed with warnings as errors. The targeted audit accepted 1,627 declarations in 82 project modules.

The clean build through maximum_action passed for 106 modules. Adding CircularBarrier to the same tree and rerunning scripts/check_circular.lean brought the closure to 107 modules and 1,829 declarations, all accepted.
