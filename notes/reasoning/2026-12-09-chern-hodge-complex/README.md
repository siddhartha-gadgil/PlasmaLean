# Auxiliary geometry for stellarator vacuum fields (N-219)

> Launch agents to push the Chern-Weil and Hodge methods as far as they can go, and others to explore complex geometry methods.

| Field | Value |
| --- | --- |
| ID and kind | N-219, construction and obstruction |
| Addresses | G-1, G-8, G-10, Q-34, Q-37, Q-39, Q-40 |
| Depends on | N-32, N-42, N-50, N-213, N-217, N-218 |
| Dependency requirement | The ordinary Euclidean Hodge star, period-normalized solid-torus Neumann field, physical arclength, static collisionless dynamics and a specified birth measure. |
| Produces | Wall control of interior field derivatives, a Euclidean collar with twist, a complete filling test, and a finite residence theorem for angular fields. |
| Difficulty | The global shape problem must reconcile field-line winding, energy barriers and particle populations on one field. |
| Evidence | Informal proofs with independent checks. A standalone Lean file checks the angular residence theorem under local identities. Exact symbolic and unvalidated numerical computations are identified separately. |
| Date | 9 December 2026 |

The [research brief](05_research_brief.md) explains what survives in physical Euclidean space. The [literature digest](02_literature_review.md) identifies which ideas came from the supplied sources. The [verification log](log.md) gives replay commands and the limits of each check.

| Construction | Derivation | Physical test |
| --- | --- | --- |
| Projective Chern representatives and gauge fields | [Curvature descent](chern-weil.md), [universal projective-plane formula](projective-flux.md), [monopole circulation](monopole-descent.md) | [Sharp sensitivity to the fibre area](hodge-stability.md) and scalar-pressure test |
| Physical Hodge representative under wall deformation | [Finite control, prescribed strength wells and population](hodge.md) | Exact interior derivatives after Euclidean bending and conserved guiding-centre energy |
| Hopf and conformal geometry | [Explicit wall and its harmonic trace](conformal-wall.md), [two-sided twist](hopf-twist.md) | [Complete harmonic filling tests](green-hierarchy.md), [filled Neumann field](filled-wall.md), [particle bounces](hopf-particles.md) |
| Holomorphic angular potentials | [Cassini tube and twistor contour](twistor.md) | [Guiding-centre and full Lorentz escape](angular-escape.md), [standalone Lean proof](lean/AngularEscape.lean) |
| Complex inverse problems for mirror actions | [Action-preserving well shears](inverse-wells.md), [Picard–Fuchs bound](action-periods.md) | Physical arclength, marked real well and Euclidean subharmonicity of field strength |

Task mode was autonomous exploratory research, with a targeted Lean check once an explicit particle identity emerged.

The [follow-up wall construction (N-220)](../2026-12-09-shaped-wall/05_final_manuscript.md) puts a controlled thermal well between two winding tori of the same filled field and gives a finite degree-five wall prescription.
