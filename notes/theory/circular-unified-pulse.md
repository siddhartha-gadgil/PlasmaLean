# One field for the tori, the measured currents and the ten-second performance tests

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-494` |
| Title | One field for the tori, the measured currents and the ten-second performance tests |
| Kind | proof |
| Addresses | `G-1`, `G-2`, `G-4`, `G-7`, `G-8`, `G-10`, `G-11`, `Q-26`, `Q-28`, `Q-43` |
| Depends on | [N-475](circular-ten-second-device.md), [N-490](circular-all-surveys.md), [N-492](circular-peak-current.md) |
| Dependency requirement | A common launch family, positive diffusion for the sharp current, observations on the marked cells and the survey estimates |
| Produces | A realized finite-pulse theorem with the same phase history and the same SI field for the magnetic surfaces, current and operating tests |
| Difficulty | Research. Two field representatives which agree almost everywhere can differ on both invariant tori. |
| Status | Verified for the calibrated gated law, the stated fixed-wall linear ideal test, the causal wall and arbitrarily large dilations. |
| Lean evidence | [ten_second_witnesses](../../PlasmaLean/Design/CircularMovingGraphRelUnifiedExistence.lean), [Device.Witnesses](../../PlasmaLean/Design/CircularMovingGraphRelUnifiedWitnesses.lean), [ten_second_unified](../../PlasmaLean/Design/CircularMovingGraphRelUnifiedDevice.lean), [Stability.Unified](../../PlasmaLean/Design/CircularMovingGraphRelUnifiedReport.lean) |
| Audit evidence | Circular and full checks at [531c0da9](https://github.com/siddhartha-gadgil/PlasmaLean/tree/531c0da9) covering 57,243 circular and 121,824 total project declarations. |
| Last updated | 2026-12-29 |

## The finite-pulse result

Start with [the existence theorem](../../PlasmaLean/Design/CircularMovingGraphRelUnifiedExistence.lean) and unfold [the witnesses](../../PlasmaLean/Design/CircularMovingGraphRelUnifiedWitnesses.lean). Choose positive values for the sheet period bound and the wall offset, a positive fraction of the linked winding current, a positive absolute transfer allowance in seconds relative to that current, and a physical detector width in $(0,20c]$. Here $c$ is the speed of light in SI units. One can demand a magnetic amplitude above any prescribed lower bound.

The construction gives one reference device. For each calibration in $[52000,52002]$ it supplies the two reacting zones and their launch jump relations. For any six strictly positive angular diffusion coefficients, choose a minimum physical scale, four positive error allowances for the electric field, magnetic field, stress and force estimates, and a positive tolerance for the normalized yield history. A **positive relative launch tolerance** then works at every sufficiently large dilation. The four allowances use the normalizations in the [operating experiment](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDeviceExperiment.lean).

At each such dilation the theorem supplies the original datum, the measurement plan on the two marked cells and a nonempty family of surveys. It produces a solution for the original launch and for every admissible change described below. Each solution uses one measured phase trace and one pointwise SI field for all the following tests.

| Test | What is proved |
| --- | --- |
| C1 | The [protected pair](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDeviceProtected.lean) is embedded, invariant and current-free with transform of magnitude at least $1/3$ throughout the pulse. [N-492](circular-peak-current.md) bounds every central section reading by a fraction of the linked winding current. [N-495](circular-pointwise-current.md) identifies a continuous representative for positive pulse times. |
| C2 | The [marked record](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDeviceRecord.lean) includes the measured kinetic observations, particle and heat budgets, and finite-pulse performance. Every admissible survey can be logged on the same field with each supplied safe plant. |
| C3 | The [fixed-wall ideal test](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDeviceLaunch.lean) applies to the positive-pressure launch, for every positive choice of the pressure-law coefficient and the two mass densities. The original test is linearized. [N-497](circular-nonlinear-minimum.md) proves the nonlinear ideal potential energy minimum at this launch. |
| C4 | The winding has positive thickness. Its physical field together with the plasma correction gives [force balance and positive volume beta at launch](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDeviceLaunch.lean). Exact equilibrium continues in the protected core. The pressure layers may move. |
| C5 | The [marked operating target](../../PlasmaLean/Design/CircularMovingGraphBurnRetainSpatialMargin.lean) is absorbed gain 16. [Performance](../../PlasmaLean/Theory/Contract/FinitePulse.lean) includes the transport and operating limits. The [heat identity](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDeviceHeat.lean) accounts for emitted radiation and storage in a distributed controller. The same trajectory admits records for every prescribed nonnegative draw. |

## Which perturbations work?

The [launch condition](../../PlasmaLean/Design/CircularMovingGraphRelSimultaneousCollar.lean) asks that the change be locally neutral, relatively small and supported in the two prescribed layers. The [initial measurements](../../PlasmaLean/Design/CircularMovingGraphRelPerturbInitial.lean) keep counts, kinetic and thermal moments, momentum, current and stress of every species. Each positive allowed amplitude admits a distinct datum. The parameter is an upper bound on relative change. At zero amplitude the original datum itself satisfies the condition.

There are explicit examples obtained by angular redistribution. The proof of [the local comparison](../../PlasmaLean/Design/CircularMovingGraphRelSimultaneousLocal.lean) only needs the support and moment assumptions in addition to the neutral size bound. The larger class of arbitrary relative neutral changes retains the survey result of [N-490](circular-all-surveys.md). In that class a change deep in the core need not preserve the initial moments.

## How the witnesses are identified

The full [simultaneous theorem](../../PlasmaLean/Design/CircularMovingGraphRelUnifiedReport.lean) first selects the complete trajectory and its simultaneous trace. For the launch subclass the exact bulk comparison supplies the missing locality clause for a [measured realization](../../PlasmaLean/Design/CircularMovingGraphRelSimultaneousMetered.lean). A change of representative then [restores the launch and the quiet-core field](../../PlasmaLean/Design/CircularMovingGraphRelSpatialUndisturbed.lean) on every point that is needed for the transform. The complete trajectory and the phase trace stay fixed.

Agreement almost everywhere in volume would be insufficient for a magnetic line on a torus. A further step is needed even after choosing the pointwise field, since the survey histories involve electric flux. The [survey reconstruction](../../PlasmaLean/Design/CircularMovingGraphRelUnifiedSurvey.lean) uses the new field itself and its Gauss law to produce fresh logs. The recorded field, counts, phase error and yield bounds give the performance estimates with those logs. Finally [the marked record](../../PlasmaLean/Design/CircularMovingGraphRelUnifiedMarked.lean) is available on the chosen field for every external draw. The [selection argument](../../PlasmaLean/Design/CircularMovingGraphRelUnifiedSelect.lean) makes all four normalized errors small at once.

## Physical scope

The result concerns the finite-pulse interpretation of the contract in the specified equations. It does not show that the entire plasma remains in stationary ideal equilibrium after release. In fact [a frozen magnetic field is obstructed](../../PlasmaLean/Design/CircularMovingGraphRelSpatialObstruction.lean) with these regular volume sources and nonzero pressure jumps.

The construction uses a calibrated gated reaction law, the chosen inverse-cube angular scattering, a control law, an insulated causal wall and a sufficiently large scale. The wall clearance used to protect the ten-second pulse exceeds ten light-seconds. There is no demonstrated engineering scale. Radiation as emitted is accounted for in the energy identity. Coupling a physical opacity law and a closed power plant to these same trajectories remains a separate task. Absorbed gain alone gives no net electrical guarantee.

[N-496](circular-continuous-process.md) gives the continuous histories with prescribed living populations at every time. [N-498](circular-preset-support.md) separates the work and momentum bounds from final winding selection.

[The four-track law](circular-four-trajectories.md) gives two incident and two outgoing histories at a common event. [N-514](circular-moving-comparison.md) compares the protected measured fields with an ideal radial pulse on the same device.

[Angular relaxation](circular-angular-relaxation.md) controls a signed meridional reading for any device if the scattering rates are sufficiently large. [The field obstruction](circular-return-cost.md) arises independently from the analytic return criterion.
