# Why charge and kinetic energy point in opposite directions

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-537` |
| Title | Why charge and kinetic energy point in opposite directions |
| Kind | proof |
| Addresses | `G-1`, `G-7`, `G-8`, `Q-43` |
| Depends on | [N-532](circular-common-winding.md), [N-534](circular-prompt-energies.md) |
| Dependency requirement | Use the same initial radial distributions, mass and charge units on the two sides |
| Produces | Explicit signs and magnitudes for the half-space launch coefficients |
| Difficulty | Research. Half-space moments for six species with calibrated speeds. |
| Status | Proved for the launch distribution. Derive these coefficients from the cumulative particle transport of the actual evolution. |
| Lean evidence | [`FirstFlux.quarter`](../../PlasmaLean/Design/CircularMovingGraphRelFirstFluxQuarter.lean), [`FirstFlux.inward`](../../PlasmaLean/Design/CircularMovingGraphRelFirstFluxCoefficients.lean), [`FirstFlux.signed_projection`](../../PlasmaLean/Design/CircularMovingGraphRelFirstFluxProjection.lean), [`FirstFlux.kinetic_projection`](../../PlasmaLean/Design/CircularMovingGraphRelFirstFluxProjection.lean) |
| Audit evidence | Circular and full audits at [49a975a0be35c0e5d9d1e39b49f4dba35e344a24](https://github.com/siddhartha-gadgil/PlasmaLean/tree/49a975a0be35c0e5d9d1e39b49f4dba35e344a24) for 71,874 and 136,455 project declarations respectively. |
| Last updated | 2026-12-29 |

## Claims and evidence

The following results are compiled Lean theorems in the default library. The model assumptions and remaining questions are given with each result.

## The two sides of a surface

At release the velocity law per electron is common to the two pressure regions. In each region alone the current vanishes by isotropy. Through a plane with a specified unit normal the outgoing half of an isotropic velocity distribution carries one quarter of the mean speed times the particle density. Subtract the opposite readings of the two regions. The result for each species is proportional to the density difference.

Take the normal from high pressure to low pressure. Faster electrons make the signed charge coefficient negative. With $k=a^2$ the inner and outer coefficients in amperes per square metre are less than $-3.1\cdot10^7/k$ and $-2.8\cdot10^8/k$ respectively. The kinetic coefficient is positive. With $\delta$ the normalized density drop, it is less than $16/6.5$ times $10^{20} c_0\delta/k$ multiplied by one keV in joules.

These half-space moments refer to the two traces of the initial distribution. Passing from a smooth phase test to a count of particles in a sharply bounded region under the evolving field and singular angular diffusion requires an additional estimate.
