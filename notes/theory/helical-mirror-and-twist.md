# A helical vacuum field with twisted flux surfaces and a magnetic well

| Field | Value |
| --- | --- |
| ID | N-218 |
| Kind | Research approach, construction and obstruction |
| Addresses | G-1, G-8, G-10, Q-35, Q-39 |
| Depends on | N-32, N-41, N-46, N-47, N-51, N-210, N-213 |
| Dependency requirement | Vacuum Maxwell and static Littlejohn model for the physical interpretation, fixed-input C2 criteria for comparison. External Neumann estimates and invariant-curve theorems are used in the informal proof. |
| Produces | Euclidean vacuum candidate, finite-time population estimate, two-energy obstruction, exact auxiliary winners and source assessment |
| Difficulty | Research. Effective radii, quantitative Neumann margins and the mass in a prescribed thermal distribution control physical usefulness. |
| Status | Informal mathematical arguments with independently checked calculations and standalone Lean fixtures |
| Lean evidence | HelicalSelection.gain_bound and winner, HelicalMirrorCheck.well_jet and double_mode_rotation_twist, MirrorClock.well_clearance and lifted_angle_crossing, PlasmaLean.Research.HarmonicBottle.endcap_floor, PeriodicMHD.shell_eigen and winner_zero. Standalone research files. |
| Audit evidence | Candidate-level torus, orbit and thermal contracts unaudited |
| Last updated | 9 December 2026 |

In normalized units the field is specified by two helical quadrupoles and an axial mirror, then by the harmonic Neumann problem on a bent tube. The coefficient ratio cancels one dangerous derivative at the mirror phase and retains nonzero twist of the return map. For a sufficiently large bend radius, the same Euclidean vacuum field has nested invariant tori and a strictly localized open set of model particles. At fixed species and temperature, the admitted cohort has probability at least c ε⁵ under a whole-device Maxwellian. A phase-volume argument counts actual parallel-velocity reversals on time scales of order k/(η ε). [Scaling argument](../reasoning/2026-12-09-conceptual-stellarator-design/thermal-scaling.md) The two-energy obstruction in the alternative López vacuum field rules out a shared regular action foliation in one specified local well. A common magnetic-flow period gives a distinct ideal-MHD instability obstruction at finite pressure. [Research brief](../reasoning/2026-12-09-conceptual-stellarator-design/05_research_brief.md)

All five supplied source documents informed the construction or a rejection test. The mathematical derivations, reviewed scope, exact arithmetic, evolutionary populations, negative controls and Lean files are linked from the research record. The next candidate-level milestone is to bound the realizable radius and thermal birth mass for the helical construction under a specified excursion limit. [Research record](../reasoning/2026-12-09-conceptual-stellarator-design/README.md) · [Sources](../reasoning/2026-12-09-conceptual-stellarator-design/supplied-sources.md) · [Evolutionary MHD benchmark](../reasoning/2026-12-09-evolve-mhd-modes/05_evolution_report.md)

The [coil construction](../reasoning/2026-12-09-conceptual-stellarator-design/coil-realization.md) realizes the interior mechanisms with finitely many closed currents at positive standoff. A [variation estimate](../reasoning/2026-12-09-conceptual-stellarator-design/coil-error.md) gives a sufficient count of order ε⁻⁴ per cell, reduced to logarithmic order by periodic quadrature when the major radius is chosen accordingly. Peak current density and engineering tolerances remain unsized.

A third helical mode improves the guaranteed Maxwellian mass to c₂ ε³. At any fixed cancellation order K the exponent becomes 1+4/K, with K-dependent constants. The [higher-order mirrors](../reasoning/2026-12-09-conceptual-stellarator-design/multipole-mirrors.md) and [optimal weights](../reasoning/2026-12-09-conceptual-stellarator-design/helical-selection.md) explain the bandwidth cost.

For the two-mode seed the joint sufficient orders are O(ε⁻⁴) aspect ratio and O(1+|log ε|) coils per cell. These are analytic asymptotics, with no numerical operating point. [Aspect-ratio derivation](../reasoning/2026-12-09-conceptual-stellarator-design/aspect-ratio.md)
