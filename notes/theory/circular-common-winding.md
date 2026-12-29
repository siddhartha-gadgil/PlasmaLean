# Which results hold on one winding?

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-532` |
| Title | Which results hold on one winding? |
| Kind | proof |
| Addresses | `G-1`, `G-4`, `G-7`, `G-8`, `Q-28`, `Q-43` |
| Depends on | [N-527](circular-dilute-vessel.md), [N-528](circular-dilute-ideal.md) |
| Dependency requirement | Retain the wall and its ideal energy data while prescribing the kinetic launch |
| Produces | A single corrected equilibrium for the two pressure surfaces, two analytic tori and fixed-wall ideal energy theorem, with a separate pulse specialization |
| Difficulty | Research. Preserving the order of the choices during the winding correction. |
| Status | Proved for the prescribed equilibrium and pulse models. Find a confinement estimate at a bounded size. |
| Lean evidence | [`coil_wall_minimum`](../../PlasmaLean/Design/CircularMovingGraphWallCoilMinimum.lean), [`ten_second_common_device`](../../PlasmaLean/Design/CircularMovingGraphRelSpatialCommonDevice.lean), [`Dilute.controlled_six`](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteReactionPulse.lean), [`Dilute.ReactionLaw.ten_seconds`](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteReactionNominal.lean) |
| Audit evidence | Circular and full audits at [49a975a0be35c0e5d9d1e39b49f4dba35e344a24](https://github.com/siddhartha-gadgil/PlasmaLean/tree/49a975a0be35c0e5d9d1e39b49f4dba35e344a24) for 71,874 and 136,455 project declarations respectively. |
| Last updated | 2026-12-29 |

## Claims and evidence

The following results are compiled Lean theorems in the default library. The model assumptions and remaining questions are given with each result.

## Why the stellarator question leads to a bounded vacuum region

Twist on a toroidal surface helps a field line sample different parts of a cross-section without relying on a net toroidal plasma current. Exact exterior quasisymmetry puts severe constraints on such a field. [Gadgil and Pingali](https://hexagonmath.org/2612.04185v1) motivated the search for a field with the desired returns on selected surfaces in a bounded region. The distinction matters. A path from the core can thread the gaps between the coils. For the total field it must cross a sheet current first. The return current on the second sheet cancels the net toroidal current, while both field jumps remain. Thus the connected vacuum region of the total field containing the core ends at the inner sheet.

[The finite-coil paper](../../paper/finite-coils/main.pdf) explains the steps from a harmonic field near a circular axis to the corrected winding. The same witness carries two nested real-analytic magnetic tori, a two-step pressure law with cancelling sheet periods, a local minimum for finite normal graphs in a fixed conducting wall, and a unique global linear ideal evolution with conserved perturbation energy. This equilibrium theorem needs no ten-second causal isolation. No claim of omnigeneity follows from the returns alone.

## Adding the kinetic experiment

The [pulse paper](../../paper/kinetic-pulse/main.pdf) uses a prepared reacting population at release. The common theorem fixes a preparation and radial sensor, then chooses the reference device for the ideal launch and several kinetic measurements. The scale thresholds and the selections of weak solutions in the different experiments retain their own quantifiers. In particular the theorem gives no uniqueness for the reacting system.

All six kinetic equations admit unrestricted compactly supported momentum tests. In the diluted experiment write $k=a^2$. The two density thresholds divide by $k$, the fast-to-thermal conversion frequency becomes $3/k$, and the controller compares $k^2$ times the physical excess, in the normalized units, to its reference switch. All four local powers come from the same populations. The specialization $k=1$ uses the ten-second preparation. The length scale remains unrestricted above, so transport in a compact device over many transits remains to be studied.
