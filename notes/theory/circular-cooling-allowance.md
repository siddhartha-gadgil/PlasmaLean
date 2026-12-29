# How much extra cooling can the feedback absorb?

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-536` |
| Title | How much extra cooling can the feedback absorb? |
| Kind | proof |
| Addresses | `G-2`, `G-7`, `G-8`, `Q-43` |
| Depends on | [N-526](circular-dilute-radiation.md), [N-531](circular-dilute-reservoir.md), [N-532](circular-common-winding.md) |
| Dependency requirement | Use the electron replacement operator, the active switch and the protected measurements |
| Produces | An explicit transfer of prescribed power from the controller to an additional cooling term |
| Difficulty | Research. Keeping all local source terms fixed while recomputing the controller action. |
| Status | Proved for an extra loss with the same momentum dependence. Compare a physically derived electron loss law with the replacement channel. |
| Lean evidence | [`Cooling.allowance`](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteCoolingDevice.lean), [`Cooling.measured`](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteCoolingMeasured.lean) |
| Audit evidence | Circular and full audits at [49a975a0be35c0e5d9d1e39b49f4dba35e344a24](https://github.com/siddhartha-gadgil/PlasmaLean/tree/49a975a0be35c0e5d9d1e39b49f4dba35e344a24) for 71,874 and 136,455 project declarations respectively. |
| Last updated | 2026-12-29 |

## Claims and evidence

The following results are compiled Lean theorems in the default library. The model assumptions and remaining questions are given with each result.

## What is allowed to change?

In the ten-second experiment the saturated controller removes heat by replacing hot electrons. At each time, almost everywhere in both protected zones, any additional loss from zero through $111014.81896986$ watts per cubic metre through this same operator can be offset by reducing the controller's contribution. The switch stays active, the combined removal stays the same and the six local kinetic sources agree exactly.

For a fraction $f$ of the specified cyclotron estimate escaping in the quiet core, the sufficient condition for this replacement model is $f|B|^2\le 0.89$ with $B$ in tesla. At two tesla this permits $f\le 0.2225$. Merely comparing energy amounts would allow $f|B|^2\le 1.018$. The larger figure does not guarantee that the controller reacts in the required way.

## What remains to be measured?

The calculation cannot determine an opacity, a radiation spectrum or how a loss changes the momentum distribution. The physical field and escape fraction must be checked together. The heat ultimately extracted still needs a destination. A passive finite store is one accounting option for a prescribed pulse. Controller costs and net electric output remain open.
