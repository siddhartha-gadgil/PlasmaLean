# Which equations and readings survive dilution

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-525` |
| Title | Which equations and readings survive dilution |
| Kind | proof |
| Addresses | `G-1`, `G-2`, `G-7`, `G-8`, `Q-43` |
| Depends on | [N-494](circular-unified-pulse.md), [N-524](circular-signed-intervals.md) |
| Dependency requirement | A ten-second record with auxiliary reference permittivity ε₀/k, k ≥ 1, and the stipulated channel scaling |
| Produces | Four weak thermal equations and all six Maxwell sources on the new clock, with instrument readings and performance |
| Difficulty | Research. Clock and density change together. Both the observer and the geometry of its tests must transform. |
| Status | Lean verifies the covariance of these equations. The target density and power ceilings change. The homogeneous reaction and radiation models retain their assumptions. |
| Lean evidence | [Contract](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDilutePerformance.lean), [thermal equations](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteEquations.lean), [Maxwell](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinDiluteMaxwell.lean), [instruments](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteInstruments.lean) |
| Audit evidence | Circular and full checks at [e9bd65c9](https://github.com/siddhartha-gadgil/PlasmaLean/tree/e9bd65c9) covering 68,436 circular and 133,017 total project declarations. |
| Last updated | 2026-12-29 |

## Two changes of scale

There is a length $\Lambda$ already in the ten-second construction. Keep it separate from the new multiplier $k=a^2\ge 1$. The earlier construction accepts every positive reference permittivity. Choose $\varepsilon_*=\varepsilon_0/k$, retaining the same speed of light. The following fields use the physical vacuum permittivity $\varepsilon_0$. With primes denoting the physical problem set
$$
 t'=kt,\quad x'=kx,\quad p'=p,\qquad
 f'_i(t',x',p)=k^{-1} f_i(t,x,p),\quad
 (E',B')(t',x')=k^{-1}(E,B)(t,x).
$$
This is a mathematical choice of reference units and equations. There is no variable dielectric in the physical device. The launch magnetic unit in the auxiliary record is larger by $a$ than in the original vacuum normalization, so the net field factor relative to that normalization is $1/a$.

The speed, mass and charge of each particle are unchanged. The streaming derivative, Lorentz term and scattering term in the distribution equation all acquire a factor $k^{-2}$ when $\nu'=\nu/k$. The prescribed source density also divides by $k^2$. This last rule follows the scaling of binary collisions. A model with independent density scales or cutoffs needs its own verification. The [weak kinetic proof](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteEquations.lean) uses smooth compact spatial tests and momentum tests at every pair of times for the four thermal species.

The current and charge density each divide by $k$. In Ampère's law the original coefficient was $1/\varepsilon_*=k/\varepsilon_0$. Thus
$$
 \frac{J'}{\varepsilon_0}=\frac1{k^2}\frac{J}{\varepsilon_*}.
$$
The same calculation works for Gauss's law. [The Maxwell theorem](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinDiluteMaxwell.lean) tests the evolution laws on every time prefix against time-dependent probes compactly supported inside the vessel. Both divergence laws hold at every time. The [source identities](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinDiluteMaxwellData.lean) compute the charge and current directly from all six slots, including the neutral slot with zero charge.

## Direct measurements

A cut $D$ becomes $kD$. Its volume multiplies by $k^3$. To prove that the [distributional perimeter](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDilutePerimeter.lean) multiplies by $k^2$, pull the compact unit vector probes back and forth and use the divergence chain rule. The mean radial field inferred from the enclosed charge then divides by $k$.

The thermal instrument recomputes number, momentum and raw second moments from the scaled distributions. The [annuli](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteProfiles.lean) retain their resolution in volume labels. The [grid cells](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteGrid.lean) used for thermal centering grow with the device. The mean velocity still comes from the entire cell, including when a cut only occupies part of it. The [flux theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteTrace.lean) tests the physical boundary current with a single smooth probe to any given tolerance on every subinterval.

| Quantity | Physical value relative to reference |
| --- | --- |
| Duration, length, integrated power over a volume at fixed time | multiplied by $k$ |
| Density, density floor, wall heat flux | divided by $k$ |
| Temperature, density times duration, absorbed gain | unchanged |
| Inventory, stored energy, cycle energy | multiplied by $k^2$ |
| Fueling and auxiliary power ceilings | multiplied by $k$ |

The zero auxiliary limit stays zero. [Performance](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDilutePerformance.lean) holds for this changed target. [N-526](circular-dilute-radiation.md) puts the field and startup budget on the same record.

**Follow-up, 29 December 2026.** [N-527](circular-dilute-vessel.md), [N-528](circular-dilute-ideal.md), [N-530](circular-dilute-helium.md), [N-531](circular-dilute-reservoir.md).
