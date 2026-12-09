# Conceptual constructions for a current-free stellarator

## Task

> The current approach is too computational. Explore various conceptual ways to come up with solutions. For instance, one may have orbits of group actions. One may also consider auxiliary problems where the solution is more "natural", say a harmonic form. You can try to complexify. Look for inspiration across the literature, but especially big break throughs like the solutions to the kakeya problem, the smooth 4D poincare conjecture etc. You can also look for evolutionary methods to refine and combine solutions starting with ones that have nice mathematical descriptions or which are low degree etc. Do a detailed exploration of ideas.

The subsequent instructions requested the whole supplied source collection, obstruction-driven design, parallel mathematical review, and actual evolutionary recombination of candidates. This investigation addresses the C2 alternatives in N-210 and Q-35, with implications for G-1, G-10 and G-8. QA2R is the existing benchmark. The new construction uses the static collisionless Littlejohn reduction and the Euclidean vacuum Maxwell equations. The geometric and dynamical arguments are informal. Selected algebraic premises and auxiliary examples have standalone Lean checks. [Theory note N-218](../../theory/helical-mirror-and-twist.md)

## Reading order

The [research brief](05_research_brief.md) gives the proposed constructions, the scope of the source results and the most decisive next experiments. The [calculations](04_research_trace.md) give derivations and exact counterexamples. The [literature review](02_literature_review.md) links the primary sources. The [question list](02_research_questions.md), [scope](01_problem_formalization.md), [example ledger](02_examples.md) and [probe plan](03_exploration_plan.md) provide the working specifications.

| Question | Argument and evidence |
| --- | --- |
| Which ingredients came from the repository's sources? | [All supplied notes, chapters and bundle](supplied-sources.md) |
| Can a characteristic class or harmonic form produce the field? | [Positive constructions, descent defect and Hopf obstruction](auxiliary-candidates.md) |
| Does a real bounded torus support a prescribed finite bounce experiment? | [Reflection-symmetric finite-bounce theorem](euclidean-transfer.md) |
| Can magnetic transform and confinement coexist in one vacuum field? | [Bending construction](helical-mirror-transfer.md), [independent twist derivation](helical-review.md), [separated invariant radii](fixed-radii.md) |
| Are there actual repeated mirror reversals? | [Recurrence and regular energy shells](mirror-recurrence.md), [finite-time population estimate](bounce-count.md) |
| What rejects a candidate before numerical optimization? | [Exact López rank test](rank-review.md), [ideal-MHD energy and current tests](mhd-obstructions.md) |
| Did crossover improve a physical result? | [Evolved degree-seven mirror](evolved-mirror.md), [periodic MHD evolution and controls](../2026-12-09-evolve-mhd-modes/05_evolution_report.md) |

The [whole-device Maxwellian estimate](thermal-scaling.md) combines the fixed radii, vacuum potential and recurrence arguments. It also gives a deterministic bounce clock when the target count is chosen before the wave amplitude.

The [well-floor drift argument](mirror-floor-drift.md) gives a deterministic clock for every admitted birth and a dimensional bound on its radial motion.

The [finite-coil construction](coil-realization.md) and [clearance-dependent error bound](coil-error.md) give a common magnetic and particle witness in the field produced by closed currents.

The [higher-order construction](multipole-mirrors.md) and [optimal helical weights](helical-selection.md) improve the thermal exponent and quantify the cost of cancellation at a fixed bandwidth. The [joint aspect-ratio estimate](aspect-ratio.md) treats the radius and coil count together.
