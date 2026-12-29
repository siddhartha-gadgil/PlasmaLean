# How could one distinguish two fast-helium laws?

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-535` |
| Title | How could one distinguish two fast-helium laws? |
| Kind | proof |
| Addresses | `G-2`, `G-7`, `G-8`, `Q-43` |
| Depends on | [N-530](circular-dilute-helium.md), [N-532](circular-common-winding.md) |
| Dependency requirement | Compare threshold counts on the same protected zone with the actual instantaneous production marginal |
| Produces | A disjoint pair of measured count ranges for conversion and for a prescribed-source continuous drag model |
| Difficulty | Research. Combining the two reaction histories with the slowing times across the birth spectrum. |
| Status | Proved for the stated responses and prescribed source. Couple a continuous slowing law to the evolution and account for spatial detector response. |
| Lean evidence | [`Sample.lineage`](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogySample.lean), [`Sample.Lineage.inventory`](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyInventory.lean), [`Diagnostic.observe`](../../PlasmaLean/Design/CircularMovingGraphRelDiagnosticVolumes.lean), [`Diagnostic.conversion_contrast`](../../PlasmaLean/Design/CircularMovingGraphRelDiagnosticDragConversion.lean), [`Drag.drag_contrast`](../../PlasmaLean/Design/CircularMovingGraphRelDiagnosticDragPulse.lean), [`Drag.absolute_numeric`](../../PlasmaLean/Design/CircularMovingGraphRelDiagnosticDragAbsolute.lean) |
| Audit evidence | Circular and full audits at [49a975a0be35c0e5d9d1e39b49f4dba35e344a24](https://github.com/siddhartha-gadgil/PlasmaLean/tree/49a975a0be35c0e5d9d1e39b49f4dba35e344a24) for 71,874 and 136,455 project declarations respectively. |
| Last updated | 2026-12-29 |

## Claims and evidence

The following results are compiled Lean theorems in the default library. The model assumptions and remaining questions are given with each result.

## A common reaction history

In the scaled experiment a single finite measure records the parent pair, neutron, fast helium, conversion and thermal daughter. Revealing the observed marks preserves the tested evolution laws up to the specified stopping times. At any fixed time the fast and thermal counts add to the cumulative number of births. This supplies a check on the kinetic and fusion accounts which uses the motion and conversion of the same daughters.

On any positive protected sample, including mixtures of the two density zones, divide the live fast count by the instantaneous local neutron production integrated over the same sample. Between $2k$ and $10k$ seconds the ratio lies between $0.3325k$ and $0.3382k$ seconds, where $k=a^2$. A neutron detector outside the vessel would also require a propagation and collection model.

## Testing the empty energy band

The discrete conversion law leaves a gap between the slow and fast helium energies in the protected region. Count helium above 350 and 1500 keV. Even with independent deterministic energy errors up to 200 keV the underlying counts agree. With a common gain and independent count errors of at most seven per cent, the ratio of low-threshold to high-threshold readings stays below 1.151.

For comparison take the same marked births, keep them in place and prescribe continuous slowing. Let the critical energy in each zone lie between 300 and 700 keV. After at least 1.10 slowing times in each occupied zone the corresponding low-threshold reading exceeds 1.180 times the high-threshold reading under the same error allowances. With a common critical energy of 500 keV the exact intermediate count after 1.105 slowing times exceeds 0.454 times the physical slowing time times the instantaneous production rate.

The comparison tests a specific idealized loss of intermediate energies. It keeps the source fixed and omits the feedback of the alternative slowing law on temperature, radiation and Maxwell fields. The assumed response bounds and the common sampled volume would require separate justification for an actual diagnostic.
