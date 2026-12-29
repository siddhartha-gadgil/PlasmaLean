# The heat store on the longer pulse

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-531` |
| Title | The heat store on the longer pulse |
| Kind | proof |
| Addresses | `G-2`, `G-7`, `G-8`, `Q-43` |
| Depends on | [N-525](circular-dilute-equations.md), [N-526](circular-dilute-radiation.md), [N-527](circular-dilute-vessel.md) |
| Dependency requirement | Ideal passive capture of the prescribed controller power, a positive allowed temperature rise and the same measured kinetic trajectory |
| Produces | A reservoir with a finite total heat capacity and exact time and energy accounting in joules |
| Difficulty | Research. Preserving the spatial energy integral and time derivative under simultaneous dilation. |
| Status | Lean closes the storage account with emitted photons counted separately. Derive the heat extraction law from a realizable mechanism and account for losses and later arrivals. |
| Lean evidence | [`Dilute.Whole.inventory`](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteStoreSample.lean), [`Dilute.Whole.capacity`](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteStoreSample.lean), [`Dilute.Store.reservoir`](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteStoreReservoir.lean), [`Dilute.Store.inventory`](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteStoreInventory.lean), [`Dilute.Store.local_ode`](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteStoreLocal.lean) |
| Audit evidence | Circular and full audits at [31f27910](https://github.com/siddhartha-gadgil/PlasmaLean/tree/31f27910) for 69,871 and 134,452 project declarations respectively. |
| Last updated | 2026-12-29 |

## Claims and evidence

The following results are compiled Lean theorems in the default library. The model assumptions and remaining questions are given with each result.

## What is installed

Fix a permissible temperature rise $\Delta>0$ in kelvin. The controller removes power according to its prescribed kinetic law. At the deposition sites place ideal isolated reservoirs initially at 300 K. The model assumes local interception. There is no heat conduction, leakage or reset. Emitted radiation is counted at the source in a separate account.

With $B$ the original upper bound on power per unit volume, set $M=(10B+1)/\Delta$. Under the time and length multiplier $\kappa=a^2$ the new power density is
$$
q_{\kappa}(t,x)=\kappa^{-2}q(t/\kappa,x/\kappa).
$$
Install $M/\kappa$ joules per cubic metre per kelvin on the enlarged capture region, zero elsewhere. The total capacity is at most the physical vessel volume times $M/\kappa$.

## What this buys

Local accumulated energy density divides by $\kappa$. The prescribed temperature history at the corresponding point is therefore identical on the stretched clock. For every location the temperature is absolutely continuous, nondecreasing and strictly below $300+\Delta$ on the closed interval. The local stored energy has derivative equal to the restricted power almost everywhere in time. One spatial exceptional set suffices for the identity between the stored increase and the unrestricted power integral at every endpoint.

The whole-space integral of the accumulated energy gains the factor $\kappa^2$. Total emitted energy and the particle and field energy in joules carry the same factor. At every instant their sum, including the controller store, equals the initial particle and field inventory. This holds with the background coil included or subtracted consistently. The proof uses the converted reference Hilbert-space energy.

The required capacity grows with size. This accounting supplies neither a method of removing heat from the plasma nor the cost of doing so. Counting radiation at emission does not determine the load when those photons reach material surfaces.

**Follow-up, 29 December 2026.** [N-536](circular-cooling-allowance.md).
