# Ten seconds on one winding with measured transport and moving pressure layers

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-475` |
| Title | Ten seconds on one winding with measured transport and moving pressure layers |
| Kind | proof |
| Addresses | `G-1`, `G-2`, `G-7`, `G-8`, `Q-26`, `Q-28`, `Q-43` |
| Depends on | [N-470](circular-fixed-wall-performance.md), [N-472](circular-relativistic-pulse.md), [N-474](circular-momentum-tail.md) |
| Dependency requirement | One winding with a positive-pressure launch and a fixed conducting wall, both calibrated cell laws and the full Maxwell pulse on large dilations |
| Produces | A common device theorem, sharp signed fluxes at the two invariant tori, exterior circulation and an obstruction to maintaining the launch field |
| Difficulty | Research. A weak spacetime solution must determine all time slices, moving fields, measured cuts and the operating history on the same device. |
| Status | Compiled Lean theorems in the default library for the stated finite-pulse model |
| Lean evidence | [`GraphMetric.ten_second_device`](../../PlasmaLean/Design/CircularMovingGraphRelSpatialTenSeconds.lean), [`Device.diagnostics`](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiagnostics.lean), [`MeteredRun.magnetic_change`](../../PlasmaLean/Design/CircularMovingGraphRelSpatialObstruction.lean) |
| Audit evidence | At `d122623b` the circular audit checked 46,382 declarations. The full Lean 4.37 audit checked 110,963. The [paper](../../paper/circular-stellarator.pdf) at `af5d91f4` cites 3,487 uniquely resolved declarations. |
| Last updated | 2026-12-28 |
| Patched by / Alternatives | [N-476](circular-measured-transport.md) separates the particle current, strengthens the transport estimates and covers restricted perturbations. [N-477](circular-cyclotron-startup.md) tests an additional radiation law. |

## What the common choice buys

The finite-pulse formulation asks how much energy and material the thermal populations can afford to lose during a useful interval. A ten-second burn can spend part of its initial reserve. A drift estimate for one trapped orbit cannot establish that budget. It takes a balance for the reacting populations at every cut, using the same electric field, reaction count and heat losses throughout.

The [device](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDevice.lean) fixes a finite winding of positive thickness, two pressure interfaces, a stationary wall and two strictly nested analytic magnetic tori in the core. The magnetic tori and the pressure interfaces are four distinct surfaces. The parameters $τ,b>0$ control the inner sheet period in current units and the wall offset of the reference construction. Physical dilation changes both lengths and winding currents.

For the [gated D–T law](circular-relativistic-pulse.md) fix $A_4$ in $[52000,52002]$ and positive permittivity. Choose six nonnegative inverse-cube scattering coefficients, an external electrical draw, a lower bound on physical scale and four positive error tolerances. [Device.experiment](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDeviceExperiment.lean) realizes these choices at a larger scale. The [record](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDeviceRecord.lean) names the actual kinetic solution, field, observer, budgets and wall. The proof selects the cap and sensors before the final scale. The measurement plan applies to the entire class of runs at that scale.

## Which claims hold where

The following statements are compiled Lean theorems. Names are relative to `PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric`.

| Region and time | Conclusion | Evidence |
| --- | --- | --- |
| At launch, away from the winding | Weak equilibrium at 512696.52288, 461426.870592 and 0 Pa. Both sheets together have zero net period. The inner period alone is nonzero. Volume beta is positive and invariant under dilation. | [Device.launch](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDeviceLaunch.lean) |
| Linearization at launch | The fixed conducting wall admits a global energy-conserving ideal evolution controlling both normal displacements. | [Device.ideal](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDeviceLaunch.lean) |
| Protected core, every time | Both tori remain invariant with irrational transform of magnitude at least $1/3$ and zero enclosed current. The electric field vanishes. The charged momentum flux is the constant isotropic pressure tensor almost everywhere on each time slice. | [Device.protection](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDeviceProtected.lean) |
| Every positive cut up to the larger magnetic cell | The normal electric reading is zero. The D, T and electron signed particle fluxes and the four-species laboratory energy flux integrate to zero on every subinterval. The corresponding rates vanish almost everywhere. | [Device.Record.marked_flow](../../PlasmaLean/Design/CircularMovingGraphRelSpatialAnchorFlux.lean) |
| Every positive cut through the outer measurement region | Signed inventory and thermal budgets hold for every pair of observation times. The thermal budget retains electric work, the sink and the change in the centering correction. | [PulsePlan.Readings.budgets](../../PlasmaLean/Design/CircularMovingGraphRelSpatialBudget.lean) |
| Released pressure layers | For every $0<T≤10$ some nonempty open interval in $(0,T)$ has a positive volume of magnetic change in the collars at each time. | [Device.Record.layer](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiagnostics.lean) |
| Exterior band, every time | Every tested meridional circulation vanishes. The enclosed Maxwell current includes displacement current. Separating the conduction contribution requires another argument. | [Device.Record.exterior](../../PlasmaLean/Design/CircularMovingGraphRelSpatialExteriorPeriodDevice.lean) |

## Why these conclusions coexist

The first step is to recover time traces from weak balance laws. A spacetime equality alone can miss an entire observation time. The [initial trace](../../PlasmaLean/Design/CircularMovingGraphRelEveryInitial.lean) fixes the actual launch. The [local comparison](../../PlasmaLean/Design/CircularMovingGraphRelOperationAgreement.lean) and finite propagation then identify the homogeneous laws in regions that the release cannot reach. The pressure and field laws refer to the same time slice. Continuous magnetic representatives agree throughout the protected open set, including the two magnetic surfaces.

Momentum inversion kills the laboratory energy flux of each [spherical population](../../PlasmaLean/Design/CircularMovingGraphRelSpatialQuietFlux.lean). The sharp-cut definition tests currents against gradients of interior approximations to the indicator. In the protected region every such pairing is zero. Passing to the [trace on any time window](../../PlasmaLean/Design/CircularMovingGraphRelSpatialQuietTrace.lean) proves zero signed transport. This allows individual crossings in both directions. The fuel inventory still falls by the measured consumption. Laboratory energy changes by deposited alpha energy less emitted radiation and the signed removal.

At the pressure jumps, keeping the magnetic field fixed would force its Maxwell generator to have a square-integrable spatial curl after averaging in time. The [one-sided limits](../../PlasmaLean/Design/CircularMovingGraphRelSpatialObstructionJump.lean) contradict this for a nonzero pressure drop. Redefining the field on the jump surface cannot fix the mismatch. This obstructs a frozen launch with regular volume sources.

The volume of the disturbed layers grows at most quadratically in the length multiplier $d$. Consequently each integral of squared electric field, squared magnetic change or squared change of a unit component of the charged momentum flux, divided by $d^3$, is bounded by its own constant times $1/d$. The [weak force estimate](../../PlasmaLean/Design/CircularMovingGraphRelSpatialAfterReleaseForce.lean) bounds the absolute residual against compactly supported tests with gradient at most one after the same normalization. These are integral estimates. They allow finite local changes in the layers.

## Energy, heat and scale

The [calibrated output](../../PlasmaLean/Design/CircularMovingGraphRelSpatialMargins.lean) is at least 816.98 keV per initial electron. Absorbed startup costs 50 keV per initial electron and the auxiliary input during the burn is zero. The gain is at least $816.98/50=16.3396$. The [mass-defect convention](../../PlasmaLean/Design/CircularMovingGraphRelSpatialRelease.lean) gives a strictly larger ratio on the same event count and input. Neither ratio pays for operating the coils, cooling the plasma or resetting the plant.

The [wall clearance](../../PlasmaLean/Design/CircularMovingGraphRelSpatialWallGap.lean) leaves more than ten light-seconds from every possible source point to the outside of the vessel. The source region itself includes a thirteen-light-second enlargement of the outer plasma. This sufficient construction is enormous. With no earlier irradiation, independent loads or conducting connections, an insulated 300 K wall receives no pulse load. The [controller accounting](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDeviceHeat.lean) includes an ideal distributed store of finite capacity for any positive allowed rise, with radiation counted at emission. A physical transfer mechanism and heat rejection before another pulse remain open.

## Interpretation

The result addresses the operational C2 and C5 tests on the same launch that carries C1, C3 and C4. It uses the specific gated reaction, angular diffusion, sensing and control laws. It does not establish exact omnigeneity, ideal equilibrium of the entire released plasma, a bound on every internal current independent of scale, nonlinear stability under arbitrary perturbations, a practical device size or net electrical production. A stricter demand for an unchanged magnetic field across released pressure sheets fails in this very example. The obstruction is specific to those sheets and regular volume sources.
