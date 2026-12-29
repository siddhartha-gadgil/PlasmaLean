# The circular vacuum construction in Lean

| Field | Value |
|---|---|
| ID | N-circular-formal |
| Kind | Formalization and dependency audit |
| Addresses | Q-41, Q-39, G-1, G-10 |
| Depends on | [N-circular-island](circular-island.md), [independent review](circular-island-independent-review.md), [N-fast-rotation-action](fast-rotation-action.md), [N-bounce-map-log](bounce-map-log.md), [N-closed-coil-realization](closed-coil-realization.md) for the proposed mathematics |
| Dependency requirement | Lean 4.37.0 and Tau Ceti v4.37.0. No informal lemma is promoted to an axiom. |
| Produces | A countable cover of possible corners by near-parallel Lipschitz graphs at small jumps, pointwise pressure balance for a selected surface field, correct circulations on every Lipschitz path and zero loop current on every poloidal section, critical anchors on every toroidal section and arbitrarily fine angular coverage as the jump vanishes, a common pressure field at critical anchors, a reversibility criterion for continuous differentiability, a bi-Lipschitz pressure coordinate, global viscosity pressure matching and uniform field control at differentiability points, strong first variation of the maximal-period field and a bound on large direction changes, exact almost-everywhere pressure balance with fixed interior, maximal toroidal period with fifth-order enclosure, exact pressure balance with two free traces, a conditional obstruction to filling the core, fifth-order pressure error with the inner field fixed, unique two-sided global field lines throughout nested open regions, embedded C1 with zero net toroidal current and absolute rotational transform at least 1/3 on two radially separated $C^2$ embedded irrational field tori, two local thermal bands for any finite horizon at sufficiently large field amplitude, positive-volume births confined for inverse-square Littlejohn time, Euclidean vacuum field, circular axis, nonresonant variational equation, a cubic magnetic normal form with nonzero twist, an open energy band with moving nondegenerate action maxima and periodic longitudinal bounces, nested invariant section boundaries, rotation on arbitrarily small section curves and field-line stability through all forward turns |
| Difficulty | Research. The small-twist circle theorem is proved in Lean. Particle twist, device-scale thermal coverage and finite winding realization remain open. |
| Status | Verified components. Q-41 remains open. |
| Lean evidence | [GraphMetric.Winding.thick](../../PlasmaLean/Design/CircularMovingGraphWindingLimit.lean), [GraphMetric.WallLinear.Stress.sheets](../../PlasmaLean/Design/CircularMovingGraphWallLinearStressSheets.lean), [GraphMetric.Matched.Mollifier.probability](../../PlasmaLean/Design/CircularMovingGraphRelMatchedKernelRegular.lean), [GraphMetric.coil_wall_prescribed](../../PlasmaLean/Design/CircularMovingGraphAuditWinding.lean), [GraphMetric.AxisAudit.straight](../../PlasmaLean/Design/CircularMovingGraphAxisAuditSlopes.lean), [GraphMetric.Withdrawal.measured_balance](../../PlasmaLean/Design/CircularMovingGraphRelWithdrawalObservation.lean), [GraphMetric.Matched.Edge.Relative.log](../../PlasmaLean/Design/CircularMovingGraphRelMatchedDevice.lean), [Bath.Burn.Rel.Control.withdrawal_identity](../../PlasmaLean/Design/CircularMovingGraphRelWithdrawalWeight.lean), [GraphMetric.Matched.smooth_packets](../../PlasmaLean/Design/CircularMovingGraphRelMatchedSpatialTotal.lean), [GraphMetric.coil_wall_prescribed](../../PlasmaLean/Design/CircularMovingGraphAuditWinding.lean), [GraphMetric.WallL2.all_traces](../../PlasmaLean/Design/CircularMovingGraphWallL2AllTraces.lean), [GraphMetric.WallLinear.Stress.stable](../../PlasmaLean/Design/CircularMovingGraphWallLinearStressStable.lean), [GraphMetric.WallL2.tangent_nearby](../../PlasmaLean/Design/CircularMovingGraphWallL2TangentNearby.lean), [GraphMetric.WallLinear.Stress.linear](../../PlasmaLean/Design/CircularMovingGraphWallLinearStressObserved.lean), [GraphMetric.Matched.calibrated_tolerance](../../PlasmaLean/Design/CircularMovingGraphRelMatchedCorrection.lean), [GraphMetric.WallLinear.Stress.cauchy](../../PlasmaLean/Design/CircularMovingGraphWallLinearStressCauchy.lean), [GraphMetric.WallLinear.Stress.local_green](../../PlasmaLean/Design/CircularMovingGraphWallLinearStressPhysical.lean), [GraphMetric.Solid.reference_pair](../../PlasmaLean/Design/CircularMovingGraphSolidAll.lean), [GraphMetric.coil_wall_prescribed](../../PlasmaLean/Design/CircularMovingGraphAuditPrescribed.lean), [GraphMetric.WallPath.Nonlinear.Audit.lift_free](../../PlasmaLean/Design/CircularMovingGraphWallFiniteFreeMinimum.lean), [GraphMetric.WallLinear.Stress.magnetic_bound](../../PlasmaLean/Design/CircularMovingGraphWallLinearStressSharp.lean), [GraphMetric.Matched.Mixture.one_tolerance](../../PlasmaLean/Design/CircularMovingGraphRelMatchedUniform.lean), [GraphMetric.WallPath.Nonlinear.Audit.free_independent](../../PlasmaLean/Design/CircularMovingGraphWallFiniteFreeTransfer.lean), [GraphMetric.WallLinear.Stress.time_pressures](../../PlasmaLean/Design/CircularMovingGraphWallLinearStressDual.lean), [GraphMetric.WallLinear.Audit.intrinsic_domain](../../PlasmaLean/Design/CircularMovingGraphWallLinearAuditDomain.lean), [GraphMetric.WallPath.Nonlinear.Audit.equal_moments](../../PlasmaLean/Design/CircularMovingGraphWallFiniteFreeMoment.lean), [GraphMetric.WallLinear.Audit.transport](../../PlasmaLean/Design/CircularMovingGraphWallLinearAuditMotionDerivative.lean), [GraphMetric.WallLinear.Audit.physical_group](../../PlasmaLean/Design/CircularMovingGraphAuditUniform.lean), [GraphMetric.AxisAudit.Pair.centered](../../PlasmaLean/Design/CircularMovingGraphSolidSpine.lean), [GraphMetric.WallData.global_magnetic](../../PlasmaLean/Design/CircularMovingGraphWallFiniteFreeMagnetic.lean), [GraphMetric.WallL2.nearby](../../PlasmaLean/Design/CircularMovingGraphWallL2Nearby.lean), [GraphMetric.Solid.reference](../../PlasmaLean/Design/CircularMovingGraphSolidWall.lean), [GraphMetric.WallPath.Nonlinear.Audit.compact_primitive](../../PlasmaLean/Design/CircularMovingGraphWallFiniteFreeOrthogonal.lean), [GraphMetric.Solid.solid](../../PlasmaLean/Design/CircularMovingGraphSolidFilled.lean), [GraphMetric.WallLinear.Audit.Collar.cone](../../PlasmaLean/Design/CircularMovingGraphWallLinearAuditCutBound.lean), [GraphMetric.WallPath.Nonlinear.Audit.image_core](../../PlasmaLean/Design/CircularMovingGraphWallFiniteFreeRegion.lean), [GraphMetric.WallL2.trace_small](../../PlasmaLean/Design/CircularMovingGraphWallL2SmallTrace.lean), [GraphMetric.WallLinear.Audit.core_collar](../../PlasmaLean/Design/CircularMovingGraphWallLinearAuditRegions.lean), [GraphMetric.VesselFamily](../../PlasmaLean/Design/CircularMovingGraphAuditWinding.lean), [GraphMetric.StableLoads.lowerL2](../../PlasmaLean/Design/CircularMovingGraphAuditActual.lean), [GraphMetric.Solid.realized_boundary](../../PlasmaLean/Design/CircularMovingGraphSolidTurn.lean), [GraphMetric.WallL2.frame](../../PlasmaLean/Design/CircularMovingGraphWallL2Piola.lean), [GraphMetric.WallLinear.Audit.trace_range](../../PlasmaLean/Design/CircularMovingGraphWallLinearAuditCriterion.lean), [GraphMetric.WallL2.regularity](../../PlasmaLean/Design/CircularMovingGraphWallL2Potential.lean), [GraphMetric.AxisAudit.reference_curve](../../PlasmaLean/Design/CircularMovingGraphAuditSeed.lean), [GraphMetric.WallLinear.Audit.moved_lift](../../PlasmaLean/Design/CircularMovingGraphWallLinearAuditCommon.lean), [GraphMetric.WallL2.Frame.coordinates](../../PlasmaLean/Design/CircularMovingGraphWallL2Dual.lean), [GraphMetric.coil_wall_prescribed](../../PlasmaLean/Design/CircularMovingGraphAuditPrescribed.lean), [GraphMetric.WallL2.SmallTangential.smooth](../../PlasmaLean/Design/CircularMovingGraphAuditStable.lean), [GraphMetric.WallPath.Nonlinear.Audit.independent](../../PlasmaLean/Design/CircularMovingGraphWallFiniteAuditTransfer.lean), [GraphMetric.WallL2.component](../../PlasmaLean/Design/CircularMovingGraphAuditWork.lean), [GraphMetric.WallLinear.Audit.domain_necessary](../../PlasmaLean/Design/CircularMovingGraphWallLinearAuditLift.lean), [GraphMetric.WallPath.Nonlinear.Audit.sharp](../../PlasmaLean/Design/CircularMovingGraphWallFiniteAuditMinimum.lean), [GraphMetric.WallL2.periodic_uniform](../../PlasmaLean/Design/CircularMovingGraphAuditMollify.lean), [GraphMetric.Meridian.period](../../PlasmaLean/Design/CircularMovingGraphAuditSigned.lean), [GraphMetric.WallLinear.Audit.paired](../../PlasmaLean/Design/CircularMovingGraphWallLinearAuditTraction.lean), [GraphMetric.AxisAudit.trajectory](../../PlasmaLean/Design/CircularMovingGraphAxisAuditPeriod.lean), [GraphMetric.fixed_wall_input](../../PlasmaLean/Design/CircularMovingGraphAuditFixed.lean), [GraphMetric.WallLinear.Audit.generator](../../PlasmaLean/Design/CircularMovingGraphWallLinearAuditIdentify.lean), [GraphMetric.AxisAudit.reading](../../PlasmaLean/Design/CircularMovingGraphAxisAuditPrepare.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.LaunchTest.Third.material](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchThirdRate.lean), [GraphMetric.Layer.density_count](../../PlasmaLean/Design/CircularMovingGraphRelLayerPressure.lean), [GraphMetric.Layer.Radial.cauchy](../../PlasmaLean/Design/CircularMovingGraphRelLayerQuadrupole.lean), [GraphMetric.Matched.tolerance](../../PlasmaLean/Design/CircularMovingGraphRelMatchedTolerance.lean), [GraphMetric.Prompt.square_duration](../../PlasmaLean/Design/CircularMovingGraphMaxwellPromptLinearSwitch.lean), [GraphMetric.Layer.tracefree](../../PlasmaLean/Design/CircularMovingGraphRelLayerShape.lean), [GraphMetric.Dilute.FirstFlux.fixed_normal](../../PlasmaLean/Design/CircularMovingGraphRelFirstFluxFixedNormal.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.LaunchTest.Galerkin.project](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchGalerkinProjection.lean), [GraphMetric.Dilute.FirstFlux.sample](../../PlasmaLean/Design/CircularMovingGraphRelFirstFluxSample.lean), [GraphMetric.Prompt.mixture_energy](../../PlasmaLean/Design/CircularMovingGraphMaxwellPromptDelayedRelease.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.LaunchTest.Galerkin.trajectory](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchGalerkinTrajectory.lean), [GraphMetric.Dilute.FirstFlux.abundance_metered](../../PlasmaLean/Design/CircularMovingGraphRelFirstFluxLaunchPiece.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.LaunchTest.Quadratic.outer_trial](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticInterval.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.LaunchTest.Quadratic.ballistic](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticDemand.lean), [GraphMetric.Dilute.FirstFlux.Surface.transfer_derivative](../../PlasmaLean/Design/CircularMovingGraphRelFirstFluxRadialDerivative.lean), [GraphMetric.Dilute.Diagnostic.BandPass.right_tail](../../PlasmaLean/Design/CircularMovingGraphRelDiagnosticBandGaussianComparison.lean), [GraphMetric.Dilute.FirstFlux.Surface.slab](../../PlasmaLean/Design/CircularMovingGraphRelFirstFluxAdditive.lean), [GraphMetric.Dilute.Diagnostic.BandPass.narrow_age](../../PlasmaLean/Design/CircularMovingGraphRelDiagnosticBandHard.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.LaunchTest.Quadratic.reachable_iff](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticColumn.lean), [GraphMetric.Dilute.FirstFlux.Frame.transport](../../PlasmaLean/Design/CircularMovingGraphRelFirstFluxNearby.lean), [GraphMetric.MeteredRun.source_even](../../PlasmaLean/Design/CircularMovingGraphMaxwellPromptCross.lean), [GraphMetric.Dilute.FirstFlux.Surface.ballistic_limit](../../PlasmaLean/Design/CircularMovingGraphRelFirstFluxReadings.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.LaunchTest.Quadratic.VacuumLaw.readout](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticBarrier.lean), [GraphMetric.Dilute.FirstFlux.Surface.area_pos](../../PlasmaLean/Design/CircularMovingGraphRelFirstFluxDevice.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.LaunchTest.Quadratic.outer_jet](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticConvex.lean), [GraphMetric.Prompt.pressure_jump](../../PlasmaLean/Design/CircularMovingGraphMaxwellPromptMinimum.lean), [GraphMetric.Dilute.FirstFlux.common](../../PlasmaLean/Design/CircularMovingGraphRelFirstFluxProjection.lean), [GraphMetric.Prompt.electric_integral](../../PlasmaLean/Design/CircularMovingGraphMaxwellPromptVessel.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.LaunchTest.outer_visible_translation](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchAlignmentVisible.lean), [GraphMetric.Dilute.Diagnostic.Drag.absolute_lower](../../PlasmaLean/Design/CircularMovingGraphRelDiagnosticDragAbsolute.lean), [GraphMetric.Prompt.scaled_deficit](../../PlasmaLean/Design/CircularMovingGraphMaxwellPromptPulse.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.LaunchTest.outer_hull_translation](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchAlignmentBoundary.lean), [GraphMetric.Dilute.Diagnostic.Drag.drag_contrast](../../PlasmaLean/Design/CircularMovingGraphRelDiagnosticDragPulse.lean), [GraphMetric.Prompt.Launch.resolved](../../PlasmaLean/Design/CircularMovingGraphMaxwellPromptWinding.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.LaunchTest.outer_translation](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchPoseBoundary.lean), [GraphMetric.Dilute.Diagnostic.Drag.above](../../PlasmaLean/Design/CircularMovingGraphRelDiagnosticDragMixture.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.LaunchTest.rigid_generator](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchSymmetrySecond.lean), [GraphMetric.Dilute.Diagnostic.Drag.high_critical](../../PlasmaLean/Design/CircularMovingGraphRelDiagnosticDragWindows.lean), [GraphMetric.Prompt.double_time](../../PlasmaLean/Design/CircularMovingGraphMaxwellPromptEnergy.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.LaunchTest.outer_covered](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchTripleBoundary.lean), [GraphMetric.Dilute.Sample.Lineage.ash_transport](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyInventory.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.LaunchTest.defining](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchOrbitRigid.lean), [GraphMetric.Dilute.Sample.Lineage.simultaneous](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyLaboratory.lean), [GraphMetric.Dilute.Sample.lineage](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyObserved.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.LaunchTest.start_acceleration](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchAccelerationRotation.lean), [GraphMetric.Dilute.Diagnostic.Response.exact](../../PlasmaLean/Design/CircularMovingGraphRelDiagnosticInstruments.lean), [GraphMetric.Gross.Tree.Kinetic.Joint.Restart.Genealogy.Descendants.realized](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyUnion.lean), [GraphMetric.Dilute.Diagnostic.shielded_numeric](../../PlasmaLean/Design/CircularMovingGraphRelDiagnosticSample.lean), [GraphMetric.Dilute.Cooling.allowance](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteCoolingMeasured.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.LaunchTest.boundary_condition](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchBulkRealize.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.LaunchTest.Matching.equations](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchBulkReduce.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.LaunchTest.Matching.full_work](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchWallFull.lean), [GraphMetric.Dilute.controlled_six](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteReactionPulse.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.LaunchTest.match_path](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFiniteMatch.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.LaunchTest.finite_response](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFiniteUnique.lean), [GraphMetric.ten_second_common_device](../../PlasmaLean/Design/CircularMovingGraphRelSpatialCommonDevice.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.LaunchTest.JointOrbit.representation](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchJointVector.lean), [GraphMetric.coil_wall_minimum](../../PlasmaLean/Design/CircularMovingGraphWallCoilMinimum.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.LaunchTest.joint_action](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchJointAction.lean), [GraphMetric.Gross.Tree.Kinetic.Joint.Restart.Genealogy.parents](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyThermal.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.LaunchTest.physical_trace](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchTraceJet.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.LaunchTest.field_five](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchShellTrace.lean), [GraphMetric.Anchor.Predictor.CovariantAt.equations](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinAnchorPredictorCovariance.lean), [GraphMetric.Dilute.Sample.census](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartTaggedCounted.lean), [GraphMetric.Dilute.Whole.inventory](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteStoreSample.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.LaunchTest.affine_jet](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchNonzero.lean), [GraphMetric.Anchor.Predictor.Loss.joint](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinAnchorPredictorDefect.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.LaunchTest.AngularAction.vector_density](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchNormalDensity.lean), [GraphMetric.Dilute.Whole.linear](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteIdealLaunch.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.LaunchTest.mixed_rate](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchMixedRate.lean), [GraphMetric.Dilute.controlled_helium](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartPhysicalExistence.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.LaunchTest.representation](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFourier.lean), [GraphMetric.Dilute.Whole.balance](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteBalance.lean), [GraphMetric.Device.Record.diluted_alphas](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartPhysicalRecord.lean), [GraphMetric.Anchor.Predictor.Loss.errors](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinAnchorPredictorFiber.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.LaunchTest.unique_shift](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFunctional.lean), [GraphMetric.Dilute.controlled](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteControl.lean), [GraphMetric.Gross.Tree.Kinetic.Joint.Restart.Complete.motion_readout](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartMarginals.lean), [GraphMetric.Device.dilute_scan](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinDiluteScan.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.LaunchTest.finite_obstruction](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchOmission.lean), [GraphMetric.Device.dilute_protection](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinDiluteProtected.lean), [GraphMetric.Device.realized_launch](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinDiluteLaunch.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.LaunchTest.polarized_iff](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchPolarized.lean), [GraphMetric.Gross.Tree.Kinetic.Joint.Restart.Complete.physical_martingales](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartShared.lean), [GraphMetric.Dilute.pulses](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDilutePulses.lean), [GraphMetric.DiluteMaxwell.laws](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinDiluteMaxwell.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.LaunchTest.tune](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchThreshold.lean), [GraphMetric.Dilute.existence](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteExistence.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.LaunchTest.balanced](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchCompatibility.lean), [GraphMetric.Dilute.equations](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteEquations.lean), [GraphMetric.Device.eventually_dilute](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinDiluteFamily.lean), [GraphMetric.Gross.Tree.Kinetic.Joint.Restart.Complete.generator_sum](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartKnownPhase.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.LaunchTest.Similar.rigid_collar](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchSpinRigid.lean), [GraphMetric.Dilute.performance](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDilutePerformance.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.LaunchTest.all_tests](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchAll.lean), [GraphMetric.Gross.Tree.Kinetic.Joint.Restart.Complete.active](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartWork.lean), [GraphMetric.Anchor.Predictor.Loss.residuals](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinAnchorCohomSlope.lean), [GraphMetric.Relaxation.Aperture.ten_seconds](../../PlasmaLean/Design/CircularMovingGraphRelSpatialRelaxAll.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.LaunchTest.realize_jet](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchPrescribe.lean), [GraphMetric.Gross.Tree.Kinetic.Joint.Restart.Complete.rate_law](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartMartingale.lean), [GraphMetric.Device.Record.compensated_alpha](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinAnchorBand.lean), [GraphMetric.Anchor.similarity](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinAnchorWall.lean), [GraphMetric.Relaxation.collar_narrow](../../PlasmaLean/Design/CircularMovingGraphRelSpatialRelaxThin.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.LaunchTest.normal_strain_positive](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchStrain.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.LaunchTest.unrestricted](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchSmall.lean), [GraphMetric.Gross.Tree.Kinetic.Joint.Restart.Uniformized.chain](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartReadingLaw.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.LaunchTest.rigid_rate](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchRigid.lean), [GraphMetric.Anchor.Return.solve](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinAnchorReturn.lean), [GraphMetric.Anchor.center_chart](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinAnchorMatch.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.LaunchTest.necessary](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchNecessary.lean), [GraphMetric.Relaxation.observe](../../PlasmaLean/Design/CircularMovingGraphRelSpatialRelaxDevice.lean), [GraphMetric.Device.Record.outgoing_flight](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointNeutralFlight.lean), [GraphMetric.Device.Record.uniformized_alpha](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFloor.lean), [GraphMetric.KAMCost.return_limit](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinKAMWindow.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.LaunchTest.extension](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFollow.lean), [GraphMetric.Relaxation.signed](../../PlasmaLean/Design/CircularMovingGraphRelSpatialRelaxSigned.lean), [GraphMetric.Device.Record.restart_alpha](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartRecord.lean), [GraphMetric.Relaxation.annular](../../PlasmaLean/Design/CircularMovingGraphRelSpatialRelaxAnnular.lean), [GraphMetric.Device.eventually_inverse_cap](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinInverseFamily.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.Slip.observed_necessary](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterObservedObstruction.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.Slip.recover](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointTimelinePhysical.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.Slip.rigid](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterShapeRigidity.lean), [Bath.Burn.Rel.Einstein.Hue.core](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinInverseSlope.lean), [GraphMetric.Relaxation.threshold](../../PlasmaLean/Design/CircularMovingGraphRelSpatialRelaxSource.lean), [Bath.Burn.Rel.Einstein.Dipole.tested](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinDipole.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.Slip.vacuum_power](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterVacuumPower.lean), [GraphMetric.Device.Record.helium_timeline](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointTimelineRecord.lean), [GraphMetric.ten_second_angular](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinUniformFamily.lean), [GraphMetric.CollarEnergy.operating](../../PlasmaLean/Design/CircularMovingGraphRelSpatialCollarTrials.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.Affine.rigid_jacobian](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterAffineRigidity.lean), [GraphMetric.Device.Record.causal_helium_tracks](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointLaunchRecord.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.Affine.shell_work](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterTransfer.lean), [GraphMetric.Device.Record.sector_contrast](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinCubic.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Scale.Comparison.Bulk.any_device](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionScaleComparisonAnyDevice.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.history](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterCoercive.lean), [GraphMetric.Device.tuned_recoil](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinRange.lean), [GraphMetric.Conduction.GyroScenarios.tuned_floor](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinFloor.lean), [GraphMetric.Gross.Tree.Kinetic.Joint.Helium.causal](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointCausal.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Scale.Comparison.Bulk.ten_second_scaled](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionScaleComparisonMarked.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.fixed_vacuum](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterTrace.lean), [GraphMetric.Device.Record.helium_tracks](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointHeliumRecord.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.rigid](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterRigidity.lean), [GraphMetric.Device.Record.distinct_opacity](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinDistinct.lean), [GraphMetric.ten_second_fundamental](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinDevice.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Outer.stationary](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterStationary.lean), [GraphMetric.Device.Record.conditional_tracks](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointConditionalRecord.lean), [GraphMetric.ten_second_bands](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinFamily.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Scale.Comparison.ten_second_comparison](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionScaleComparisonDevice.lean), [GraphMetric.Device.Record.brightness](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinRecord.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.solve_iff](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyJumpSlice.lean), [GraphMetric.Device.Record.kinetic_tracks](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointTrackRecord.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.transverse](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyTransverse.lean), [GraphMetric.Gross.Tree.Kinetic.Joint.Renewal.fresh](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRevealed.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Scale.prescribed_radial](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionScaleRadialDuration.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.shape](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyShape.lean), [GraphMetric.Gross.Tree.Kinetic.Joint.Renewal.partition_all](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRounds.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.pulses](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyPulses.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.jets_closure](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorHomologyJetClosure.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.rest_limit](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyLimitState.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.existence](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyExistence.lean), [GraphMetric.Device.Record.join_neutron](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointNeutralRecord.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.uniform_run](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyUniform.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.uniform_layer](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorHomologyUniform.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Homology.Slice.core_state](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyCore.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Scale.prescribed](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionScaleDuration.lean), [GraphMetric.Device.Record.neutron_sde](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointNeutral.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Scale.solution](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionScaleEnergy.lean), [GraphMetric.Device.Record.fast_sde](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointAlpha.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Scale.regular_pulse](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionScaleJetFamily.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Drift.fast_solution](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDriftFastSolution.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Scale.vacuum](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionScaleVacuum.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Drift.magnetic_solution](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDriftMagneticSolution.lean), [GraphMetric.Device.Record.paired_lower](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointLower.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Drift.uniform_smooth_device](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorDriftJetTheorem.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Drift.common_interval](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDriftUniformPulse.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Drift.uniform_device](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorDriftJetDevice.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Drift.uniform_solution](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDriftUniformSolution.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Drift.uniform_layer](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorDriftUniform.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Drift.travelling_family](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDriftDevice.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Drift.moving_transform](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDriftSpeed.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Drift.solution](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDriftSolution.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Drift.layer](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorDriftMHD.lean), [GraphMetric.Gross.Tree.Kinetic.Joint.Participants.conserved](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointContact.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Drift.from_layer](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDriftJoin.lean), [GraphMetric.Device.Record.kinetic_reactions](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRecord.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Drift.balance](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDriftExtend.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Drift.momentum](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDriftWork.lean), [GraphMetric.Gross.Tree.Kinetic.Joint.join_pair](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointParticipants.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Interior.stable_family](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorFamilyDevice.lean), [GraphMetric.Device.active](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorActiveAxis.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Interior.MHD.continuous_branch](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorFamilyContinuous.lean), [Hyperbolic.Symmetric.wellposed](../../PlasmaLean/Design/CircularMovingGraphWallFiniteCauchyFamilyTheorem.lean), [GraphMetric.ten_second_motion](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorDevice.lean), [Hyperbolic.Advance.local_uniform](../../PlasmaLean/Design/CircularMovingGraphWallFiniteCauchyFamilyUnique.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Interior.exists_motion](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorExistence.lean), [Hyperbolic.solve](../../PlasmaLean/Design/CircularMovingGraphWallFiniteCauchyExistence.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Interior.from_solver](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorMHDLaunch.lean), [Hyperbolic.Symmetric.advance](../../PlasmaLean/Design/CircularMovingGraphWallFiniteCauchyUniform.lean), [Hyperbolic.work_bound](../../PlasmaLean/Design/CircularMovingGraphWallFiniteCauchyVariation.lean), [Hyperbolic.Symmetric.control](../../PlasmaLean/Design/CircularMovingGraphWallFiniteCauchyEnergy.lean), [Hyperbolic.Advance.approximate](../../PlasmaLean/Design/CircularMovingGraphWallFiniteCauchyIterate.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Interior.MHD.collar](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorMHDCollar.lean), [GraphMetric.Device.Record.kinetic_sde](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingLevyRecord.lean), [Hyperbolic.Localized.controlled](../../PlasmaLean/Design/CircularMovingGraphWallFiniteCauchyChain.lean), [Hyperbolic.control_of_square](../../PlasmaLean/Design/CircularMovingGraphWallFiniteCauchyMiddle.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Interior.Cone.collar](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorConeCollar.lean), [Hyperbolic.limit](../../PlasmaLean/Design/CircularMovingGraphWallFiniteCauchyLimit.lean), [GraphMetric.Device.Record.kinetic_driven](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingProductRecord.lean), [Hyperbolic.D_centered](../../PlasmaLean/Design/CircularMovingGraphWallFiniteCauchyDiffShift.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Interior.pulse_family_from_eulerian](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDilationEulerian.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Solution.sustained](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDilationSustained.lean), [GraphMetric.Gross.Tree.Kinetic.TangentialDriver.recover](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingReconstructAngular.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Interior.Cell.duration](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDilationInterior.lean), [GraphMetric.Device.Record.kinetic_tangential](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingLiftRecord.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Interior.pulse_from_eulerian](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorEulerian.lean), [GraphMetric.WallPath.Nonlinear.Reduced.weighted_no_exit](../../PlasmaLean/Design/CircularMovingGraphWallFiniteReducedExamples.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Interior.pulse_data](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorLaunch.lean), [GraphMetric.Stability.Peak.KineticFamily.guarantees](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakUncutFamily.lean), [GraphMetric.Device.Record.kinetic_representation](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingItoRecord.lean), [GraphMetric.ten_second_uncut_readings](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakSensorDevice.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Spectrum.logarithmic](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionSpectrumExamples.lean), [GraphMetric.ten_second_fixed_aperture](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakApertureDevice.lean), [GraphMetric.WallPath.Nonlinear.Evolution.Rest.solution](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionRest.lean), [GraphMetric.Device.Record.kinetic_angular_system](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingSdeRecord.lean), [GraphMetric.WallPath.Nonlinear.Evolution.no_exit](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionNoExit.lean), [GraphMetric.Device.Record.kinetic_covariance](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingCovRecord.lean), [GraphMetric.WallPath.Nonlinear.Relative.allowed](../../PlasmaLean/Design/CircularMovingGraphWallFiniteRelativeFlux.lean), [GraphMetric.Conduction.Sections.RateReadings.aperture](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakApertureMeter.lean), [GraphMetric.WallPath.Nonlinear.Evolution.conserved](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionConservation.lean), [GraphMetric.Device.Record.kinetic_controlled](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingPathControlRecord.lean), [GraphMetric.ten_second_common_family](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakCommonFamily.lean), [GraphMetric.ten_second_all_zones](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakZoneDevice.lean), [GraphMetric.WallPath.Nonlinear.Material.vacuum_work](../../PlasmaLean/Design/CircularMovingGraphWallFiniteMaterialWork.lean), [GraphMetric.WallPath.Nonlinear.Gap.harmonic_rate](../../PlasmaLean/Design/CircularMovingGraphWallFiniteGapMinimum.lean), [GraphMetric.WallPath.Nonlinear.Material.rate](../../PlasmaLean/Design/CircularMovingGraphWallFiniteMaterial.lean), [GraphMetric.ten_second_common_observers](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakBoxDevice.lean), [GraphMetric.ten_second_uniform_rates](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakUniformDevice.lean), [GraphMetric.WallPath.Nonlinear.physical_fields](../../PlasmaLean/Design/CircularMovingGraphWallFinitePhysicalFields.lean), [GraphMetric.Device.Record.kinetic_dynamics](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingPathRecord.lean), [GraphMetric.WallPath.Nonlinear.endpoint_physical_no_exit](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEndpoint.lean), [GraphMetric.ten_second_charged_support](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakChargedFamily.lean), [GraphMetric.Device.Record.kinetic_process](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingGridProcessRecord.lean), [GraphMetric.ten_second_nonnegative](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakNonnegative.lean), [GraphMetric.WallPath.Nonlinear.physical_no_exit](../../PlasmaLean/Design/CircularMovingGraphWallFiniteBudget.lean), [GraphMetric.Gross.Tree.Kinetic.Ledger.real_martingale](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingGridRealMart.lean), [GraphMetric.WallPath.Nonlinear.Trial.advected_density](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEulerTotal.lean), [GraphMetric.WallPath.Nonlinear.harmonic_vacuum](../../PlasmaLean/Design/CircularMovingGraphWallFiniteHarmonic.lean), [GraphMetric.WallPath.Nonlinear.Trial.advected_change](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEuler.lean), [GraphMetric.WallPath.Nonlinear.Coercive.no_exit](../../PlasmaLean/Design/CircularMovingGraphWallFiniteNoExit.lean), [GraphMetric.ten_second_preset](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakMatched.lean), [GraphMetric.Gross.Tree.Kinetic.Ledger.path_equation](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingGridPath.lean), [GraphMetric.Stability.Peak.priced_unified](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakUnified.lean), [GraphMetric.ten_second_minimum](../../PlasmaLean/Design/CircularMovingGraphWallFiniteDevice.lean), [GraphMetric.WallPath.Nonlinear.coercive](../../PlasmaLean/Design/CircularMovingGraphWallFiniteCoercive.lean), [GraphMetric.WallPath.Nonlinear.region](../../PlasmaLean/Design/CircularMovingGraphWallFiniteIntegral.lean), [GraphMetric.ten_second_supported](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakExistence.lean), [GraphMetric.Device.Record.kinetic_ledger](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingGridDevice.lean), [GraphMetric.Conduction.priced_devices](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakFamily.lean), [GraphMetric.Conduction.Sections.universal_peak](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakUniversal.lean), [GraphMetric.Conduction.Sections.ContinuousSections.points](../../PlasmaLean/Design/CircularMovingGraphRelUnifiedPoint.lean), [GraphMetric.Conduction.Sections.ContinuousSections.derivative](../../PlasmaLean/Design/CircularMovingGraphRelMeridianSharpHeatTraceDerivative.lean), [GraphMetric.ConeGeometry.universal_m7](../../PlasmaLean/Design/CircularMovingGraphRelAnnuliUniversal.lean), [GraphMetric.Device.Record.kinetic_grid](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingGridRecord.lean), [GraphMetric.Conduction.Sections.continuous_sections_eventually](../../PlasmaLean/Design/CircularMovingGraphRelMeridianSharpHeatTraceDevices.lean), [GraphMetric.Conduction.Sections.peak_control](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakMeters.lean), [GraphMetric.Conduction.Transit.Heat.Signed.approximate_read](../../PlasmaLean/Design/CircularMovingGraphRelMeridianSharpHeatTraceInterior.lean), [GraphMetric.Gross.Tree.Kinetic.Conditional.time_windows](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingClockExact.lean), [GraphMetric.ten_second_witnesses](../../PlasmaLean/Design/CircularMovingGraphRelUnifiedExistence.lean), [GraphMetric.Device.Record.kinetic_kernels](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingIndexed.lean), [Bath.Burn.Rel.Mild.Pulse.Retarded.Timelike.resolved_price](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakResolved.lean), [GraphMetric.ten_second_combined](../../PlasmaLean/Design/CircularMovingGraphRelSimultaneousDevice.lean), [GraphMetric.Device.Record.kinetic_slab](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingRecord.lean), [Bath.Burn.Rel.Mild.Pulse.Retarded.Timelike.path_price](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakIntegrated.lean), [GraphMetric.ten_second_peak](../../PlasmaLean/Design/CircularMovingGraphRelResolutionsDevice.lean), [GraphMetric.Conduction.PlanarResponse.Opening.Growing.thin_snapshots](../../PlasmaLean/Design/CircularMovingGraphRelMeridianSharpHeatRuns.lean), [GraphMetric.Gross.Tree.Kinetic.weighted](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingSources.lean), [GraphMetric.ten_second_ranges](../../PlasmaLean/Design/CircularMovingGraphRelPeaksReduction.lean), [GraphMetric.Conduction.Transit.Heat.launched](../../PlasmaLean/Design/CircularMovingGraphRelMeridianSharpHeatLaunch.lean), [GraphMetric.Conduction.Sections.PhysicalCurrents.work](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakSharp.lean), [GraphMetric.Gross.Transition.Forward.slab](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingSlab.lean), [GraphMetric.Gross.Transition.Ordered.unit_couple](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingStep.lean), [Bath.Burn.Rel.Mild.PathCap.Budget.momentum](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakMomentum.lean), [GraphMetric.Conduction.PlanarResponse.Opening.Growing.snapshots](../../PlasmaLean/Design/CircularMovingGraphRelSnapshotsUniform.lean), [GraphMetric.Conduction.Transit.Heat.generator_bound](../../PlasmaLean/Design/CircularMovingGraphRelMeridianSharpHeatBound.lean), [Bath.Burn.Rel.Mild.Pulse.Retarded.Timelike.scan_path](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakSensor.lean), [GraphMetric.Device.Record.kinetic_balance](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeGeneratorExpected.lean), [Bath.Burn.Rel.Mild.Column.Sheet.Coordinates.jump_phase](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakColumn.lean), [GraphMetric.Conduction.Sections.peak_from_slabs](../../PlasmaLean/Design/CircularMovingGraphRelMeridianSharpLocal.lean), [GraphMetric.ten_second_prescribed](../../PlasmaLean/Design/CircularMovingGraphRelBandsDevice.lean), [GraphMetric.ten_second_prescribed_of_slabs](../../PlasmaLean/Design/CircularMovingGraphRelMeridianSharpScenarios.lean), [GraphMetric.Device.Record.cadlag_histories](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCadlagHistories.lean), [GraphMetric.ten_second_neutral_all_surveys](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilitySupAllSurveys.lean), [GraphMetric.Conduction.PlanarResponse.Opening.Growing.closing](../../PlasmaLean/Design/CircularMovingGraphRelMeridionalClosing.lean), [GraphMetric.Conduction.Sections.TimeControl.sharp_absolute](../../PlasmaLean/Design/CircularMovingGraphRelMeridianSharpAbsolute.lean), [GraphMetric.Gross.Tree.regular_paths](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeRegularPaths.lean), [GraphMetric.Conduction.Transit.Flux.thin_cut](../../PlasmaLean/Design/CircularMovingGraphRelTangentFluxExpanding.lean), [GraphMetric.ten_second_neutral_all_sweeps](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilitySupAllSweeps.lean), [GraphMetric.ten_second_neutral_unrestricted](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilitySupUniversal.lean), [GraphMetric.Conduction.PlanarResponse.Opening.Growing.local_passage](../../PlasmaLean/Design/CircularMovingGraphRelColumnarLocal.lean), [GraphMetric.Stability.Supremum.strong](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilitySupStrong.lean), [GraphMetric.Conduction.Transit.Flux.action_bound](../../PlasmaLean/Design/CircularMovingGraphRelTangentFluxAction.lean), [GraphMetric.Stability.Supremum.uniform_interior](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilitySupInterior.lean), [GraphMetric.Device.Record.simultaneous_paths](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeSimultaneous.lean), [GraphMetric.Conduction.Transit.column_bound](../../PlasmaLean/Design/CircularMovingGraphRelTangentColumn.lean), [GraphMetric.Device.Record.microscopic_paths](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeMicroscopic.lean), [GraphMetric.Stability.Supremum.Window.driven](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilitySupDriven.lean), [GraphMetric.Conduction.PlanarResponse.Opening.device_mean_meridian](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarSectorMeridian.lean), [GraphMetric.Stability.Supremum.Sensitivity.kinetic](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilitySupKinetic.lean), [GraphMetric.Gross.Tree.prepare](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeDepth.lean), [GraphMetric.Conduction.PlanarResponse.Opening.Growing.raw_reading](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarSectorRaw.lean), [GraphMetric.Stability.Supremum.combined_stable](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilitySupTransfer.lean), [GraphMetric.Conduction.Sections.Typical.common](../../PlasmaLean/Design/CircularMovingGraphRelSurveyCommon.lean), [GraphMetric.Device.Record.sampled_limit](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossJoinSampled.lean), [GraphMetric.Conduction.PlanarResponse.Opening.normal_flux_zero](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarSectorFlat.lean), [GraphMetric.Conduction.Sections.responses](../../PlasmaLean/Design/CircularMovingGraphRelTemporalDevice.lean), [GraphMetric.ten_second_neutral_centered](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityCentral.lean), [GraphMetric.Device.Record.paired_limit](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossJoinPaired.lean), [GraphMetric.Conduction.Sections.currents](../../PlasmaLean/Design/CircularMovingGraphRelSectionThreshold.lean), [GraphMetric.Stability.Preassigned.escape](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityEscape.lean), [GraphMetric.Conduction.PlanarResponse.Opening.device_sector_meridian](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarSectorDevice.lean), [GraphMetric.Device.Record.joined](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossJoinRecord.lean), [GraphMetric.ten_second_fixed_width](../../PlasmaLean/Design/CircularMovingGraphRelWindowScenarios.lean), [GraphMetric.ten_second_neutral_preassigned](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPreassigned.lean), [GraphMetric.Gross.Join.glue](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossJoinTheorem.lean), [GraphMetric.ten_second_neutral_performance](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityAdaptive.lean), [GraphMetric.ten_second_fixed_width](../../PlasmaLean/Design/CircularMovingGraphRelWindowScenarios.lean), [GraphMetric.Stability.Balancing.thermal](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilitySignalsSI.lean), [GraphMetric.Conduction.PlanarResponse.Opening.device_weak_meridian](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarWeakDevice.lean), [GraphMetric.Conduction.PlanarResponse.Opening.meridional_form](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarWeakForm.lean), [GraphMetric.Device.Record.microscopic_limit](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossWindowsSequence.lean), [GraphMetric.ten_second_neutral_profiles](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilitySurveyed.lean), [GraphMetric.Conduction.PlanarResponse.Opening.torus_integral](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarTubePair.lean), [GraphMetric.Conduction.polar_devices](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionMagneticDevices.lean), [GraphMetric.Device.Record.resolved](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossWindowsResolved.lean), [GraphMetric.Conduction.PlanarResponse.Opening.Growing.column_readings](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarColumnPair.lean), [GraphMetric.Stability.Budgeted.diagnosed](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityMargins.lean), [GraphMetric.ten_second_fixed_width](../../PlasmaLean/Design/CircularMovingGraphRelWindowScenarios.lean), [GraphMetric.Device.Record.phase_observations](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossMarksRecord.lean), [GraphMetric.ten_second_neutral_transport](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityControlled.lean), [GraphMetric.Device.Record.drift_paths](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossActionSuperposition.lean), [GraphMetric.Conduction.PlanarResponse.Opening.device_nonzero](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarDevice.lean), [GraphMetric.Device.Record.sharp_paths](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossActionRecord.lean), [GraphMetric.ten_second_toroidal](../../PlasmaLean/Design/CircularMovingGraphRelToroidalScenarios.lean), [GraphMetric.ten_second_neutral_records](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityMetered.lean), [GraphMetric.Conduction.PlanarResponse.Opening.Growing.readings](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarMeterPair.lean), [GraphMetric.Stability.observe](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityRecord.lean), [GraphMetric.Device.Record.current_measures](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossCurrentAlive.lean), [GraphMetric.Conduction.PlanarResponse.Opening.Expanding.inner_probe](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarProbeLimit.lean), [GraphMetric.Stability.Robust.obstruction](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityObstruction.lean), [GraphMetric.ten_second_gross_light](../../PlasmaLean/Design/CircularMovingGraphRelCrossScenarios.lean), [GraphMetric.Device.Record.current_paths](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossCurrentRecord.lean), [GraphMetric.ten_second_neutral_gain](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityRobust.lean), [GraphMetric.Device.Record.partition](../../PlasmaLean/Design/CircularMovingGraphRelStockEvents.lean), [GraphMetric.Conduction.PlanarResponse.Opening.meridional_current](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarMeridian.lean), [GraphMetric.ten_second_fusing](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityFusing.lean), [GraphMetric.ten_second_assisted](../../PlasmaLean/Design/CircularMovingGraphRelOnsetScenarios.lean), [GraphMetric.Stability.yield_error](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityYield.lean), [GraphMetric.Conduction.PlanarResponse.Opening.current_cut_limit](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarAveraged.lean), [GraphMetric.Gross.Clock.SpatialLaw.duration](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossClockDuration.lean), [GraphMetric.Conduction.PlanarResponse.Opening.drive_limit](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarDrive.lean), [GraphMetric.ten_second_averaged](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityAveraged.lean), [GraphMetric.Device.Record.marked_exits](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossClockRound.lean), [GraphMetric.Conduction.PlanarResponse.Opening.nonzero](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarCut.lean), [GraphMetric.Device.Record.radiation_export](../../PlasmaLean/Design/CircularMovingGraphRelStripHistory.lean), [GraphMetric.ten_second_regional](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityRegional.lean), [GraphMetric.Gross.Clock.Window.chain](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossClockMonotone.lean), [GraphMetric.Device.Record.radiation_history](../../PlasmaLean/Design/CircularMovingGraphRelFluxHistory.lean), [GraphMetric.ten_second_neutral](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityDevice.lean), [GraphMetric.Conduction.PlanarResponse.Opening.overshoot](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarExcess.lean), [GraphMetric.ten_second_grey](../../PlasmaLean/Design/CircularMovingGraphRelGreyScenarios.lean), [GraphMetric.PhotonCost.revised_gain](../../PlasmaLean/Design/CircularMovingGraphRelSpatialPhotonCostPrefix.lean), [GraphMetric.Device.Record.survival](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossConeRecord.lean), [GraphMetric.Conduction.PlanarResponse.launch_nonzero](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarLaunch.lean), [GraphMetric.Conduction.magnetic_envelope](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionMagneticEnvelope.lean), [GraphMetric.Conduction.comparison_family](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionMagneticJoint.lean), [GraphMetric.Conduction.PlanarResponse.remaining](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarPeriods.lean), [GraphMetric.Device.Record.dark](../../PlasmaLean/Design/CircularMovingGraphRelPhotonDark.lean), [GraphMetric.Device.Record.tiny_labels](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTinyLabels.lean), [GraphMetric.ten_second_round_scenarios](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossRoundScenarios.lean), [GraphMetric.ten_second_gyro_test](../../PlasmaLean/Design/CircularMovingGraphRelGyroScenarios.lean), [GraphMetric.ten_second_exit_envelope](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossFamily.lean), [GraphMetric.Conduction.MagneticBall.rms](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionMagneticRMS.lean), [GraphMetric.Device.Record.tiny_cuts](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTinyDevice.lean), [Bath.Burn.Rel.Gyro.obstruction](../../PlasmaLean/Design/CircularMovingGraphRelGyroObstruction.lean), [GraphMetric.ten_second_magnetic_conduction](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionMagnetic.lean), [GraphMetric.ten_second_gross_transport](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossScenarios.lean), [GraphMetric.ten_second_conduction](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionScenarios.lean), [GraphMetric.Conduction.arbitrarily_small](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionFraction.lean), [GraphMetric.ten_second_net_transport](../../PlasmaLean/Design/CircularMovingGraphRelSpatialNetScenarios.lean), [GraphMetric.Device.Record.ae_active_boundary](../../PlasmaLean/Design/CircularMovingGraphRelStressObstructionAe.lean), [GraphMetric.ten_second_population](../../PlasmaLean/Design/CircularMovingGraphRelPopulationUniform.lean), [GraphMetric.Device.robust_diagnostics](../../PlasmaLean/Design/CircularMovingGraphRelPerturbDiagnostics.lean), [GraphMetric.Device.Record.active_boundary](../../PlasmaLean/Design/CircularMovingGraphRelStressObstructionEdge.lean), [GraphMetric.Device.conduction_ratio](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionRelative.lean), [GraphMetric.ten_second_scenarios](../../PlasmaLean/Design/CircularMovingGraphRelPerturbScenarios.lean), [GraphMetric.ten_second_collar](../../PlasmaLean/Design/CircularMovingGraphRelPerturbMeasured.lean), [GraphMetric.Device.conduction](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionDevice.lean), [GraphMetric.Device.Record.pressure_change](../../PlasmaLean/Design/CircularMovingGraphRelStressObstruction.lean), [GraphMetric.ten_second_robust](../../PlasmaLean/Design/CircularMovingGraphRelPerturbDevice.lean), [GraphMetric.Perturb.Profile.si_launch](../../PlasmaLean/Design/CircularMovingGraphRelPerturbCounts.lean), [GraphMetric.Perturb.Profile.localized_ne](../../PlasmaLean/Design/CircularMovingGraphRelPerturbNonzero.lean), [GraphMetric.Device.diagnostics](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiagnostics.lean), [GraphMetric.MeteredRun.magnetic_change](../../PlasmaLean/Design/CircularMovingGraphRelSpatialObstruction.lean), [GraphMetric.ten_second_device](../../PlasmaLean/Design/CircularMovingGraphRelSpatialTenSeconds.lean), [GraphMetric.Distributed.uniform](../../PlasmaLean/Design/CircularMovingGraphRelHeatUniform.lean), [GraphMetric.MeteredRun.Undisturbed.core_balance](../../PlasmaLean/Design/CircularMovingGraphRelSpatialCoreBalance.lean), [GraphMetric.WallLinear.Dilated.scaled](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDynamic.lean), [GraphMetric.coil_canonical](../../PlasmaLean/Design/CircularMovingGraphRelSpatialCanonicalWall.lean), [GraphMetric.coil_quantified](../../PlasmaLean/Design/CircularMovingGraphRelSpatialQuantified.lean), [GraphMetric.coil_operating](../../PlasmaLean/Design/CircularMovingGraphRelSpatialOperating.lean), [GraphMetric.microscopic](../../PlasmaLean/Design/CircularMovingGraphRelOperationMicroscopic.lean), [GraphMetric.CompleteRun.system_gauss](../../PlasmaLean/Design/CircularMovingGraphRelEveryGaussRun.lean), [Bath.Burn.Rel.Mild.Pulse.WholePulse.every](../../PlasmaLean/Design/CircularMovingGraphRelEveryTrace.lean), [GraphMetric.coil_full](../../PlasmaLean/Design/CircularMovingGraphRelRetardedCompleteCoil.lean), [GraphMetric.StoppedRun.high_scan](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancyHighScan.lean), [GraphMetric.SheetRun.Ready.observe](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancySheetObserve.lean), [GraphMetric.SheetRun.Selected.bulk](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancySheetBulk.lean), [GraphMetric.SheetRun.Selected.across](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancySheetAcross.lean), [Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Lab.physical](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancyLabKinetic.lean), [Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.witness_ae](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancyMaxwellPair.lean), [Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Laws.both](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancyTwoProbes.lean), [Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rotate.Across.vanish](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancyRigidity.lean), [Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rotate.Across.inputs](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancyTubeInputs.lean), [Bath.Burn.Rel.Mild.Pulse.Discrepancy.Comparison.Prefix.absolute](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancyAbsolute.lean), [Bath.Burn.Rel.Mild.Pulse.Discrepancy.Comparison.Prefix.fixed](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancyFirst.lean), [Bath.Burn.Rel.Mild.Pulse.Discrepancy.sample_bound](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancyReactionSample.lean), [Bath.Burn.Rel.Mild.Pulse.Discrepancy.Comparison.actual](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancyComparison.lean), [Bath.Burn.Rel.Mild.Column.Sheet.Coordinates.localize](../../PlasmaLean/Design/CircularMovingGraphRelColumnSheetCompact.lean), [Bath.Burn.Rel.Mild.Pulse.Sample.discrepancy](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancySample.lean), [Bath.Burn.Rel.Mild.Column.Change.WeakSpin.approximation](../../PlasmaLean/Design/CircularMovingGraphRelColumnWeakSpinEquation.lean), [Cone.spherical_smoothed](../../PlasmaLean/Design/CircularMovingGraphConeGradientLaw.lean), [Bath.Burn.Rel.Mild.Column.Change.Multiplier.interfaces](../../PlasmaLean/Design/CircularMovingGraphRelColumnMultiplierInterfaces.lean), [Bath.Burn.Rel.Mild.Column.Change.Gain.realized](../../PlasmaLean/Design/CircularMovingGraphRelColumnGainActual.lean), [Bath.Burn.Rel.Mild.Column.Change.Multiplier.split](../../PlasmaLean/Design/CircularMovingGraphRelColumnMultiplierSplit.lean), [Bath.Burn.Rel.Mild.Column.Change.Multiplier.issued](../../PlasmaLean/Design/CircularMovingGraphRelColumnMultiplierIssued.lean), [Bath.Burn.Rel.Mild.Column.Change.Absorption.both_bounds](../../PlasmaLean/Design/CircularMovingGraphRelColumnPairedRecover.lean), [Bath.Burn.Rel.Mild.Column.Change.Absorption.upper_bound](../../PlasmaLean/Design/CircularMovingGraphRelColumnPairedUpper.lean), [Bath.Burn.Rel.Mild.Column.Change.Energy.uniform](../../PlasmaLean/Design/CircularMovingGraphRelColumnEnergyFinal.lean), [Bath.Burn.Rel.Mild.Column.Change.realized_square](../../PlasmaLean/Design/CircularMovingGraphRelColumnIntegratedLaw.lean), [Bath.Burn.Rel.Mild.Column.Change.signal_trace](../../PlasmaLean/Design/CircularMovingGraphRelColumnConvectionTrace.lean), [Bath.Burn.Rel.Mild.Column.Change.actual_adjoint](../../PlasmaLean/Design/CircularMovingGraphRelColumnAdjointFieldLaw.lean), [Bath.Burn.Rel.Mild.Column.Change.local_trace](../../PlasmaLean/Design/CircularMovingGraphRelColumnAverageTrace.lean), [Bath.Burn.Rel.Mild.Column.Change.moment](../../PlasmaLean/Design/CircularMovingGraphRelColumnTimeMoment.lean), [Bath.Burn.Rel.Mild.Column.Shared.interfaces](../../PlasmaLean/Design/CircularMovingGraphRelColumnInterfaces.lean), [Bath.Burn.Rel.Mild.Column.Inventory.derivative](../../PlasmaLean/Design/CircularMovingGraphRelColumnInventoryProbe.lean), [Bath.Burn.Rel.Mild.Column.Realization.side](../../PlasmaLean/Design/CircularMovingGraphRelColumnUntouchedSide.lean), [Bath.Burn.Rel.Mild.Column.realize_inverse_cube](../../PlasmaLean/Design/CircularMovingGraphRelColumnEndpointCube.lean), [Bath.Burn.Rel.Mild.Column.realize](../../PlasmaLean/Design/CircularMovingGraphRelColumnRealize.lean), [Bath.Burn.Rel.Mild.Column.product_law](../../PlasmaLean/Design/CircularMovingGraphRelColumnProductLaw.lean), [Bath.Burn.Rel.Mild.Column.stopped_sample](../../PlasmaLean/Design/CircularMovingGraphRelColumnStopped.lean), [Bath.Burn.Rel.Mild.Column.weak_signal](../../PlasmaLean/Design/CircularMovingGraphRelColumnWeak.lean), [Bath.Burn.Rel.Mild.Column.Model.control](../../PlasmaLean/Design/CircularMovingGraphRelColumnControl.lean), [Bath.Burn.Rel.Mild.Column.Parallel.side](../../PlasmaLean/Design/CircularMovingGraphRelColumnCancel.lean), [Bath.Burn.Rel.Mild.Column.reference](../../PlasmaLean/Design/CircularMovingGraphRelColumnReference.lean), [Bath.Burn.Rel.Mild.Column.slab](../../PlasmaLean/Design/CircularMovingGraphRelColumnTrace.lean), [Bath.Burn.Rel.Mild.Column.Slab.local_drive](../../PlasmaLean/Design/CircularMovingGraphRelColumnSlab.lean), [GraphMetric.WallData.total_energy](../../PlasmaLean/Design/CircularMovingGraphRelGlobalEnergyTotal.lean), [Planar.Kinetic.field](../../PlasmaLean/Design/CircularMovingGraphPlanarKinetic.lean), [GraphMetric.ShortBurn.inverse_cube](../../PlasmaLean/Design/CircularMovingGraphRelRetardedCubic.lean), [GraphMetric.coil_short](../../PlasmaLean/Design/CircularMovingGraphRelRetardedCoil.lean), [GraphMetric.StoppedRun.lifetime](../../PlasmaLean/Design/CircularMovingGraphRelRetardedLifetime.lean), [Bath.Burn.Rel.Mild.Pulse.Retarded.Caps.net](../../PlasmaLean/Design/CircularMovingGraphRelRetardedCaps.lean), [Bath.Burn.Rel.Mild.Pulse.Retarded.balance](../../PlasmaLean/Design/CircularMovingGraphRelRetardedBalance.lean), [GraphMetric.Sheet.wall_electric](../../PlasmaLean/Design/CircularMovingGraphMaxwellKirchhoffBound.lean), [GraphMetric.StoppedRun.blowup](../../PlasmaLean/Design/CircularMovingGraphRelCapDynamicsBlowup.lean), [Bath.Burn.Rel.Mild.Pulse.Sample.kinetic_local](../../PlasmaLean/Design/CircularMovingGraphRelProductLimitKineticLocal.lean), [GraphMetric.ConeGeometry.wall_m7](../../PlasmaLean/Design/CircularMovingGraphRelConeWave.lean), [GraphMetric.StoppedRun.dilated](../../PlasmaLean/Design/CircularMovingGraphRelCapStopDilated.lean), [Bath.Burn.Rel.Mild.Pulse.winding_throughout](../../PlasmaLean/Design/CircularMovingGraphRelSpectrumWinding.lean), [GraphMetric.PlanarCap.launch_limits](../../PlasmaLean/Design/CircularMovingGraphRelCapTraceCases.lean), [MaxwellGroup.Kernel.sampled_limit](../../PlasmaLean/Design/CircularMovingGraphMaxwellSmoothUniform.lean), [Bath.Burn.Rel.Mild.Pulse.stopped_moments](../../PlasmaLean/Design/CircularMovingGraphRelSpectrumStopped.lean), [GraphMetric.coil_local](../../PlasmaLean/Design/CircularMovingGraphRelCapFamily.lean), [Bath.Burn.Rel.Mild.Pulse.compact_moment](../../PlasmaLean/Design/CircularMovingGraphRelSpectrumCompact.lean), [Bath.Burn.Rel.Kernel.Local.Reaction.CellLimit.law](../../PlasmaLean/Design/CircularMovingGraphRelProductLimitLaw.lean), [GraphMetric.ControlledBurn.uncut](../../PlasmaLean/Design/CircularMovingGraphRelGateReleased.lean), [Bath.Burn.Rel.Mild.Pulse.controlled_balance](../../PlasmaLean/Design/CircularMovingGraphRelGateBudgetSpace.lean), [GraphMetric.coil_controlled](../../PlasmaLean/Design/CircularMovingGraphRelGatePulse.lean), [Bath.Burn.Rel.Transfer.Sensors.term](../../PlasmaLean/Design/CircularMovingGraphRelGateControl.lean), [Bath.Burn.Rel.Mild.Pulse.energy_derivative](../../PlasmaLean/Design/CircularMovingGraphRelBudgetDerivative.lean), [GraphMetric.coil_smoothed](../../PlasmaLean/Design/CircularMovingGraphRelMildFamily.lean), [Bath.Burn.Rel.Mild.Source.pulse](../../PlasmaLean/Design/CircularMovingGraphRelMildPulse.lean), [Bath.Burn.Rel.Mild.Evolution.fuel](../../PlasmaLean/Design/CircularMovingGraphRelMildFuel.lean), [Bath.Burn.Rel.Mild.Safe.coupled](../../PlasmaLean/Design/CircularMovingGraphRelMildEvolution.lean), [Bath.Burn.Rel.Mild.coupled](../../PlasmaLean/Design/CircularMovingGraphRelMildFeedback.lean), [Bath.Burn.Rel.Mild.solve](../../PlasmaLean/Design/CircularMovingGraphRelMildPath.lean), [WaveZone.response](../../PlasmaLean/Design/CircularMovingGraphWaveZoneResponse.lean), [WaveZone.motion_estimate](../../PlasmaLean/Design/CircularMovingGraphWaveZoneLorentz.lean), [MaxwellGroup.coil_initial](../../PlasmaLean/Design/CircularMovingGraphMaxwellSmoothSolenoidal.lean), [WaveZone.remove_rate](../../PlasmaLean/Design/CircularMovingGraphWaveZoneJump.lean), [MaxwellGroup.Kernel.slope_bound](../../PlasmaLean/Design/CircularMovingGraphMaxwellSmoothSpatial.lean), [WaveZone.Sequence.phase](../../PlasmaLean/Design/CircularMovingGraphWaveZoneSequence.lean), [GraphMetric.coil_kinetic](../../PlasmaLean/Design/CircularMovingGraphRelKineticWall.lean), [GraphMetric.Cuts.SI.System.spatial](../../PlasmaLean/Design/CircularMovingGraphCutSISpatial.lean), [GraphMetric.Cuts.SI.System.Fixed.observed](../../PlasmaLean/Design/CircularMovingGraphCutSIPhase.lean), [Bath.Burn.Rel.Kernel.Zone.species_equations](../../PlasmaLean/Design/CircularMovingGraphRelStationarySystem.lean), [GraphMetric.Cuts.SI.System.local_laws](../../PlasmaLean/Design/CircularMovingGraphCutSISources.lean), [MaxwellGroup.weak_schwartz](../../PlasmaLean/Design/CircularMovingGraphMaxwellGroup.lean), [GraphMetric.coil_reacting](../../PlasmaLean/Design/CircularMovingGraphRelDevice.lean), [Bath.Burn.Rel.Kernel.Zone.released](../../PlasmaLean/Design/CircularMovingGraphRelReference.lean), [Bath.Burn.Rel.Kernel.Zone.emissions](../../PlasmaLean/Design/CircularMovingGraphRelProduct.lean), [Bath.AngleTest.annulus](../../PlasmaLean/Design/CircularMovingGraphAngleTest.lean), [Bath.Burn.Rel.Kernel.paired](../../PlasmaLean/Design/CircularMovingGraphRelPair.lean), [Bath.Burn.Rel.Control.equation](../../PlasmaLean/Design/CircularMovingGraphRelRelax.lean), [Bath.Burn.Rel.Kernel.isotropic_stocks](../../PlasmaLean/Design/CircularMovingGraphRelIsotropic.lean), [Bath.Burn.Rel.Kernel.K4](../../PlasmaLean/Design/CircularMovingGraphRelKernelReserve.lean), [Compensated.generator_bound](../../PlasmaLean/Design/CircularMovingGraphCompensatedGenerator.lean), [Bath.Burn.Rel.reserve_exists](../../PlasmaLean/Design/CircularMovingGraphRelReservePower.lean), [Bath.Burn.Rel.Kernel.calibrated](../../PlasmaLean/Design/CircularMovingGraphRelKernelCut.lean), [GraphMetric.Cuts.Capped.centered](../../PlasmaLean/Design/CircularMovingGraphCutKineticGrid.lean), [Bath.Burn.Rel.Kernel.averages](../../PlasmaLean/Design/CircularMovingGraphRelKernelMoments.lean), [Driven.fixed_cap](../../PlasmaLean/Design/CircularMovingGraphDriven.lean), [GraphMetric.coil_tested_retained](../../PlasmaLean/Design/CircularMovingGraphCutWallFamily.lean), [GraphMetric.Cuts.wall_tested](../../PlasmaLean/Design/CircularMovingGraphCutReadout.lean), [Bath.Burn.Rel.Kernel.checked_kernel](../../PlasmaLean/Design/CircularMovingGraphRelKernelCheck.lean), [Lateral.uniform](../../PlasmaLean/Design/CircularMovingGraphLateralWindow.lean), [GraphMetric.Cuts.measured_performance](../../PlasmaLean/Design/CircularMovingGraphCutMeasured.lean), [GraphMetric.Cuts.Cube.Correction.Valid.primitive](../../PlasmaLean/Design/CircularMovingGraphCutCubeSum.lean), [GraphMetric.Cuts.record](../../PlasmaLean/Design/CircularMovingGraphCutRecord.lean), [Cone.spherical_phase](../../PlasmaLean/Design/CircularMovingGraphConePhase.lean), [Bath.Burn.Rel.Collision.Incident.products_regular](../../PlasmaLean/Design/CircularMovingGraphRelCollisionJacobian.lean), [GraphMetric.Cuts.ledger_of_support](../../PlasmaLean/Design/CircularMovingGraphCutLedgerSeal.lean), [GraphMetric.Cuts.wall_performance](../../PlasmaLean/Design/CircularMovingGraphCutInventoryTransfer.lean), [Cone.spherical](../../PlasmaLean/Design/CircularMovingGraphTransverse.lean), [GraphMetric.Cuts.eventual_profiles](../../PlasmaLean/Design/CircularMovingGraphCutProfileLimit.lean), [GraphMetric.coil_rel_wall](../../PlasmaLean/Design/CircularMovingGraphRelWall.lean), [Bath.Burn.Rel.EventLedger.performance](../../PlasmaLean/Design/CircularMovingGraphRelEventGain.lean), [Cone.Comparison.vanish](../../PlasmaLean/Design/CircularMovingGraphCone.lean), [GraphMetric.Cuts.Observes.rates](../../PlasmaLean/Design/CircularMovingGraphCutFluxTrace.lean), [Planar.Sources.pulse](../../PlasmaLean/Design/CircularMovingGraphPlanar.lean), [GraphMetric.Cuts.resolved](../../PlasmaLean/Design/CircularMovingGraphCutResolution.lean), [Bath.Burn.Retain.spatial_family_scaled](../../PlasmaLean/Design/CircularMovingGraphBurnRetainSpatialFamily.lean), [GraphMetric.Dilation.variational_scale](../../PlasmaLean/Design/CircularMovingGraphWallScaleBurn.lean), [GraphMetric.coil_wall_variation_retained](../../PlasmaLean/Design/CircularMovingGraphWallVariationFamily.lean), [GraphMetric.WallPath.common](../../PlasmaLean/Design/CircularMovingGraphWallCommon.lean), [GraphMetric.WallPath.wall_jump](../../PlasmaLean/Design/CircularMovingGraphWallJump.lean), [GraphMetric.coil_wall_evolution_retained](../../PlasmaLean/Design/CircularMovingGraphWallEvolutionFamily.lean), [GraphMetric.coil_wall_retained_beta](../../PlasmaLean/Design/CircularMovingGraphWallBeta.lean), [GraphMetric.WallClose.closable](../../PlasmaLean/Design/CircularMovingGraphWallCloseStrain.lean), [GraphMetric.coil_wall_retained](../../PlasmaLean/Design/CircularMovingGraphWallFamily.lean), [GraphMetric.conducting_retained](../../PlasmaLean/Design/CircularMovingGraphWallSelect.lean), [GraphMetric.narrow_wall](../../PlasmaLean/Design/CircularMovingGraphWallGap.lean), [GraphMetric.coil_retained](../../PlasmaLean/Design/CircularMovingGraphBurnRetainJoint.lean), [GraphMetric.coil_joint_select](../../PlasmaLean/Design/CircularMovingGraphBurnJoint.lean), [Bath.Burn.nominal_deposit_sharp](../../PlasmaLean/Design/CircularMovingGraphBurnCorrelationNominal.lean), [Bath.Burn.correlation_bound](../../PlasmaLean/Design/CircularMovingGraphBurnCorrelation.lean), [Bath.Burn.alpha_availability](../../PlasmaLean/Design/CircularMovingGraphBurnHazardDeposit.lean), [Bath.Burn.Bosch.event_energy](../../PlasmaLean/Design/CircularMovingGraphBurnBoschEvent.lean), [GraphMetric.coil_joint_performance](../../PlasmaLean/Design/CircularMovingGraphBurnJoint.lean), [Burn.Operating.spatial_transfer](../../PlasmaLean/Design/CircularMovingGraphBurnSpatialTransfer.lean), [GraphMetric.coil_homogeneous_performance](../../PlasmaLean/Design/CircularMovingGraphBurnCoil.lean), [Burn.Operating.homogeneous_performance](../../PlasmaLean/Design/CircularMovingGraphBurnContractPulse.lean), [Bath.Burn.Bosch.nominal](../../PlasmaLean/Design/CircularMovingGraphBurnBoschNominal.lean), [Bath.Burn.Bosch.scalar_sums](../../PlasmaLean/Design/CircularMovingGraphBurnBoschSums.lean), [Burn.exists_cell](../../PlasmaLean/Design/CircularMovingGraphBurnEvolution.lean), [Burn.exists_depletion](../../PlasmaLean/Design/CircularMovingGraphBurnFuel.lean), [Bath.Burn.panel_launch](../../PlasmaLean/Design/CircularMovingGraphBurnPanelLaunch.lean), [Bath.Burn.window_launch](../../PlasmaLean/Design/CircularMovingGraphBurnCalibrateSmooth.lean), [Bath.Burn.kernel_moments](../../PlasmaLean/Design/CircularMovingGraphBurnGaussianMoments.lean), [Bath.Serre.tensor_lower](../../PlasmaLean/Design/CircularMovingGraphSerreTensor.lean), [Burn.Cell.performance](../../PlasmaLean/Design/CircularMovingGraphBurnPerformance.lean), [Bath.angular_floor_limit](../../PlasmaLean/Design/CircularMovingGraphGasFloorLimit.lean), [GraphMetric.coil_dt_mesh](../../PlasmaLean/Design/CircularMovingGraphGasLaunchCoil.lean), [MeshDomain.pitch](../../PlasmaLean/Design/CircularMovingGraphGasPitch.lean), [GraphMetric.coil_equilibrium_mesh](../../PlasmaLean/Design/CircularMovingGraphCoilMesh.lean), [Bath.entropy_step](../../PlasmaLean/Design/CircularMovingGraphEntropyStep.lean), [GraphMetric.coil_equilibrium_wall](../../PlasmaLean/Design/CircularMovingGraphCoilWallExists.lean), [Bath.ModalFlow.lost_integral](../../PlasmaLean/Design/CircularMovingGraphExitChartFlux.lean), [Bath.sphere_drop](../../PlasmaLean/Design/CircularMovingGraphAngularSphere.lean), [Bath.grounded_flight](../../PlasmaLean/Design/CircularMovingGraphGroundedFlight.lean), [Bath.flight_step](../../PlasmaLean/Design/CircularMovingGraphFlightStep.lean), [Bath.modal_step](../../PlasmaLean/Design/CircularMovingGraphModalStep.lean), [Bath.ouKick_dual](../../PlasmaLean/Design/CircularMovingGraphOUKickDual.lean), [Bath.retention](../../PlasmaLean/Design/CircularMovingGraphBathControl.lean), [GraphMetric.coil_equilibrium_common](../../PlasmaLean/Design/CircularMovingGraphCoilCommon.lean), [GraphMetric.coil_equilibrium_weak](../../PlasmaLean/Design/CircularMovingGraphCoilWeak.lean), [GraphMetric.Skew.evolution](../../PlasmaLean/Design/CircularMovingGraphSkewEvolution.lean), [GraphMetric.coil_equilibrium_galerkin](../../PlasmaLean/Design/CircularMovingGraphCoilGalerkin.lean), [GraphMetric.coil_equilibrium_growth](../../PlasmaLean/Design/CircularMovingGraphCoilGrowth.lean), [GraphMetric.coil_equilibrium_reduction](../../PlasmaLean/Design/CircularMovingGraphCoilReduction.lean), [GraphMetric.coil_equilibrium_response](../../PlasmaLean/Design/CircularMovingGraphCoilResponse.lean), [GraphMetric.coil_equilibrium_ideal_high](../../PlasmaLean/Design/CircularMovingGraphCoilIdealHigh.lean), [GraphMetric.coil_equilibrium_high](../../PlasmaLean/Design/CircularMovingGraphCoilHigh.lean), [GraphMetric.coil_equilibrium_transverse](../../PlasmaLean/Design/CircularMovingGraphCoilTransverse.lean), [Flights.weak_continuity](../../PlasmaLean/Design/CircularMovingGraphWeakContinuity.lean), [GraphMetric.coil_equilibrium_protected](../../PlasmaLean/Design/CircularMovingGraphCoilProtected.lean), [GraphMetric.coil_equilibrium_thermal](../../PlasmaLean/Design/CircularMovingGraphCoilThermal.lean), [GraphMetric.coil_equilibrium_inventory](../../PlasmaLean/Design/CircularMovingGraphCoilInventory.lean), [GraphMetric.coil_equilibrium_scattering](../../PlasmaLean/Design/CircularMovingGraphCoilScattering.lean), [GraphMetric.coil_equilibrium_spatial](../../PlasmaLean/Design/CircularMovingGraphCoilSpatial.lean), [GraphMetric.coil_equilibrium_pulse](../../PlasmaLean/Design/CircularMovingGraphCoilPulse.lean), [GraphMetric.coil_equilibrium_transform](../../PlasmaLean/Design/CircularMovingGraphCoilTransform.lean), [GraphMetric.coil_equilibrium_tori](../../PlasmaLean/Design/CircularMovingGraphCoilTori.lean), [GraphMetric.coil_equilibrium_strength](../../PlasmaLean/Design/CircularMovingGraphCoilStrength.lean), [GraphMetric.coil_equilibrium_hits](../../PlasmaLean/Design/CircularMovingGraphCoilHits.lean), [GraphMetric.coil_equilibrium_dynamics](../../PlasmaLean/Design/CircularMovingGraphCoilDynamics.lean), [GraphMetric.exterior_cancellation](../../PlasmaLean/Design/CircularMovingGraphCurrentExterior.lean), [GraphMetric.coil_equilibrium_exists](../../PlasmaLean/Design/CircularMovingGraphCoilExistence.lean), [GraphMetric.coil_equilibrium_exists](../../PlasmaLean/Design/CircularMovingGraphCoilExistence.lean), [GraphMetric.stack_coil_equilibrium](../../PlasmaLean/Design/CircularMovingGraphStackCoils.lean), [GraphMetric.loop_pressure_paths](../../PlasmaLean/Design/CircularMovingGraphLoopPressure.lean), [GraphMetric.incident_harmonic](../../PlasmaLean/Design/CircularMovingGraphIncidentHarmonic.lean), [GraphMetric.shell_projected_change](../../PlasmaLean/Design/CircularMovingGraphShellDirection.lean), [GraphMetric.incident_neumann](../../PlasmaLean/Design/CircularMovingGraphIncidentLoad.lean), [GraphMetric.joint_pressure_paths](../../PlasmaLean/Design/CircularMovingGraphJointPressure.lean), [GraphMetric.pointwise_incident_family](../../PlasmaLean/Design/CircularMovingGraphPointwiseIncident.lean), [GraphMetric.ShiftEnergy.realized_incident_family](../../PlasmaLean/Design/CircularMovingGraphIncidentRealization.lean), [GraphMetric.ShiftEnergy.incident_family](../../PlasmaLean/Design/CircularMovingGraphIncidentFamily.lean), [GraphMetric.ShiftEnergy.exterior_observation](../../PlasmaLean/Design/CircularMovingGraphExteriorObservation.lean), [GraphMetric.ShiftEnergy.exterior_operator](../../PlasmaLean/Design/CircularMovingGraphExteriorOperator.lean), [GraphMetric.weak_response_operator](../../PlasmaLean/Design/CircularMovingGraphWeakOperator.lean), [GraphMetric.control_graphs](../../PlasmaLean/Design/CircularMovingGraphJointControl.lean), [GraphMetric.incident_pressure_paths](../../PlasmaLean/Design/CircularMovingGraphIncidentPressure.lean), [GraphMetric.material_pressure](../../PlasmaLean/Design/CircularMovingGraphMaterialPressure.lean), [GraphMetric.differentiable_incident_graphs](../../PlasmaLean/Design/CircularMovingGraphFixedIncident.lean), [GraphMetric.smooth_incident_graphs](../../PlasmaLean/Design/CircularMovingGraphSmoothIncident.lean), [vacuum_jets_on_compacts](../../PlasmaLean/Design/CircularMovingInteriorJets.lean), [GraphMetric.active_response](../../PlasmaLean/Design/CircularMovingGraphActiveResponse.lean), [GraphMetric.regular_response](../../PlasmaLean/Design/CircularMovingGraphAction.lean), [GraphMetric.normalized_graphs](../../PlasmaLean/Design/CircularMovingGraphNormalized.lean), [GraphMetric.spectral_incident_graphs](../../PlasmaLean/Design/CircularMovingGraphVectorTraces.lean), [GraphMetric.sharp_incident_graphs](../../PlasmaLean/Design/CircularMovingGraphSharpIncident.lean), [GraphMetric.incident_graphs](../../PlasmaLean/Design/CircularMovingGraphIncident.lean), [GraphMetric.continued_incident_graphs](../../PlasmaLean/Design/CircularMovingGraphRealizedGraphs.lean), [GraphMetric.fixed_incident_graphs](../../PlasmaLean/Design/CircularMovingGraphRealizedGraphs.lean), [GraphMetric.far_field](../../PlasmaLean/Design/CircularMovingGraphFarField.lean), [GraphMetric.local_graphs](../../PlasmaLean/Design/CircularMovingGraphLocalGraphs.lean), [GraphMetric.graph_stack_classical](../../PlasmaLean/Design/CircularMovingGraphStackClassical.lean), [GraphMetric.graph_stack_recovery](../../PlasmaLean/Design/CircularMovingGraphStackRecovery.lean), [GraphMetric.recover_local_two](../../PlasmaLean/Design/CircularMovingGraphLocalRecover.lean), [GraphMetric.RegularMove.current_match](../../PlasmaLean/Design/CircularMovingGraphMovedCurrent.lean), [CurvedFace.damped_domains](../../PlasmaLean/Design/CircularMovingSmoothLiftDomains.lean), [GraphMetric.graph_stack_vacuum](../../PlasmaLean/Design/CircularMovingGraphStackVacuum.lean), [GraphMetric.graph_stack_flux](../../PlasmaLean/Design/CircularMovingGraphStackFlux.lean), [GraphMetric.graph_stack_transport](../../PlasmaLean/Design/CircularMovingGraphOrientation.lean), [GraphMetric.CurrentTraces.transport](../../PlasmaLean/Design/CircularMovingGraphPiola.lean), [GraphMetric.graph_stack_currents](../../PlasmaLean/Design/CircularMovingGraphCurrents.lean), [CurvedFace.regular_equilibrium](../../PlasmaLean/Design/CircularMovingRegularEquilibrium.lean), [GraphMetric.harmonic_shape](../../PlasmaLean/Design/CircularMovingGraphHarmonicShape.lean), [GraphMetric.WeakShape.classical_fields](../../PlasmaLean/Design/CircularMovingGraphClassicalFields.lean), [GraphMetric.WeakShape.near_two](../../PlasmaLean/Design/CircularMovingGraphMixedShape.lean), [GraphMetric.interior_recovery](../../PlasmaLean/Design/CircularMovingGraphWeakHarmonic.lean), [GraphMetric.weak_shape](../../PlasmaLean/Design/CircularMovingGraphWeakShape.lean), [GraphMetric.response_shape](../../PlasmaLean/Design/CircularMovingGraphRepresentative.lean), [GraphMetric.graph_stack](../../PlasmaLean/Design/CircularMovingGraphStack.lean), [AmbientShift.gradient_regular](../../PlasmaLean/Design/CircularMovingGraphRegularityData.lean), [GraphMetric.graph_response](../../PlasmaLean/Design/CircularMovingGraphWeakResponse.lean), [CurvedFace.graph_domains](../../PlasmaLean/Design/CircularMovingGraphDomains.lean), [CurvedFace.material_equilibrium](../../PlasmaLean/Design/CircularMovingMaterialEquilibrium.lean), [TraceProduct.row_variation](../../PlasmaLean/Design/CircularMovingPressurePath.lean), [CurvedFace.physical_equilibrium](../../PlasmaLean/Design/CircularMovingPhysicalEquilibrium.lean), [AmbientShift.RegularTangent.smooth_loads](../../PlasmaLean/Design/CircularMovingSmoothLoads.lean), [CurvedFace.orbit_equilibrium](../../PlasmaLean/Design/CircularMovingOrbitEquilibrium.lean), [Frequency.atom_mixed](../../PlasmaLean/Design/CircularMovingMixedEnergy.lean), [polynomial_upper](../../PlasmaLean/Design/CircularMovingPolynomialUpper.lean), [CurvedFace.cartesian_equilibrium](../../PlasmaLean/Design/CircularMovingCartesianEquilibrium.lean), [CurvedFace.spectral_equilibrium](../../PlasmaLean/Design/CircularMovingSpectralEquilibrium.lean), [DerivativeBounds.of_surface_pair](../../PlasmaLean/Design/CircularMovingPairTrials.lean), [DerivativeBounds.of_spectral](../../PlasmaLean/Design/CircularMovingSpectralTrials.lean), [DerivativeBounds.of_real_fourier](../../PlasmaLean/Design/CircularMovingRealTrials.lean), [Persist.polynomial_coercivity](../../PlasmaLean/Design/CircularMovingPolynomialCoercivity.lean), [CurvedFace.frame_lift](../../PlasmaLean/Design/CircularMovingFrameLift.lean), [Frequency.flat_collar](../../PlasmaLean/Design/CircularMovingFlatCollar.lean), [SmoothBoundary.dual_coercivity](../../PlasmaLean/Design/CircularMovingDualCoercivity.lean), [SmoothBoundary.inner_angular_energy](../../PlasmaLean/Design/CircularMovingAngularBound.lean), [Frequency.neumann_decay](../../PlasmaLean/Design/CircularMovingOperatorDecay.lean), [Frequency.folded_entry](../../PlasmaLean/Design/CircularMovingFrequencyReal.lean), [CurvedFace.derivative_equilibrium](../../PlasmaLean/Design/CircularMovingDerivativeEquilibrium.lean), [CurvedFace.galerkin_equilibrium](../../PlasmaLean/Design/CircularMovingGalerkinEquilibrium.lean), [CurvedFace.compact_equilibrium](../../PlasmaLean/Design/CircularMovingCompactEquilibrium.lean), [CurvedFace.variational_equilibrium](../../PlasmaLean/Design/CircularMovingVariationalEquilibrium.lean), [PressureEstimates.of_energy](../../PlasmaLean/Design/CircularMovingEnergyShift.lean), [CurvedFace.paired_equilibrium](../../PlasmaLean/Design/CircularMovingPairedEquilibrium.lean), [CurvedFace.control_equilibrium](../../PlasmaLean/Design/CircularMovingControlPressure.lean), [CurvedFace.estimated_equilibrium](../../PlasmaLean/Design/CircularMovingEstimatedEquilibrium.lean), [CurvedFace.trace_equilibrium](../../PlasmaLean/Design/CircularMovingTraceEquilibrium.lean), [CurvedFace.trace_pressure](../../PlasmaLean/Design/CircularMovingTracePressure.lean), [CurvedFace.weak_pressure](../../PlasmaLean/Design/CircularMovingWeakPressure.lean), [CurvedFace.shape_pressure](../../PlasmaLean/Design/CircularMovingShapePressure.lean), [CurvedFace.incident_layer](../../PlasmaLean/Design/CircularMovingIncidentLayer.lean), [Construction.Flow.Persist.CoerciveShellStack.incident](../../PlasmaLean/Design/CircularMovingStackIncident.lean), [Construction.Flow.Persist.CurvedFace.shell_exterior](../../PlasmaLean/Design/CircularMovingSheetExterior.lean), [Construction.Flow.Persist.CurvedFace.vacuum_pressure](../../PlasmaLean/Design/CircularMovingVacuumPressure.lean), [Construction.Flow.Persist.CurvedFace.chart_pressure](../../PlasmaLean/Design/CircularMovingChartPressure.lean), [Construction.Flow.Persist.CurvedFace.kernel_pressure](../../PlasmaLean/Design/CircularMovingKernelPressure.lean), [Construction.Flow.Persist.CurvedFace.neumann_pressure](../../PlasmaLean/Design/CircularMovingNeumannPressure.lean), [CoilControl.SmoothBoundary.source_identity](../../PlasmaLean/Design/CircularMovingPotential.lean), [Construction.Flow.Persist.CurvedFace.layer_pressure](../../PlasmaLean/Design/CircularMovingLayerPressure.lean), [Construction.Flow.Persist.CurvedFace.exterior_pressure](../../PlasmaLean/Design/CircularMovingExteriorPressure.lean), [Construction.Flow.Persist.CurvedFace.annular_pressure](../../PlasmaLean/Design/CircularMovingAnnularPressure.lean), [Construction.Flow.Persist.CoerciveShellStack.observation](../../PlasmaLean/Design/CircularMovingObservation.lean), [Construction.Flow.Persist.CurvedFace.dipole_stack_data](../../PlasmaLean/Design/CircularMovingDipoleStack.lean), [Construction.Flow.Persist.CoerciveShells.pair](../../PlasmaLean/Design/CircularMovingTermination.lean), [Construction.Flow.SmallInterior.pair](../../PlasmaLean/Design/CircularMovingInteriorPair.lean), [Construction.Flow.cancelling_coercive_shells](../../PlasmaLean/Design/CircularMovingCoercive.lean), [Construction.Flow.cancelling_return_construction](../../PlasmaLean/Design/CircularMovingCancellation.lean), [Construction.Flow.Persist.center_control](../../PlasmaLean/Design/CircularMovingCenterControl.lean), [Construction.Flow.Persist.pinned_control](../../PlasmaLean/Design/CircularMovingPinnedControl.lean), [Construction.Flow.Persist.short_flow](../../PlasmaLean/Design/CircularMovingFlowShort.lean), [Construction.Flow.controlled_return_construction](../../PlasmaLean/Design/CircularMovingControlledReturn.lean), [Construction.Flow.real_return_construction](../../PlasmaLean/Design/CircularMovingRealReturn.lean), [Construction.Flow.Persist.uniform_pinned](../../PlasmaLean/Design/CircularMovingCommonSixFamily.lean), [Construction.Flow.drop_return_radius](../../PlasmaLean/Design/CircularMovingRadius.lean), [Construction.Flow.comparison_return_construction](../../PlasmaLean/Design/CircularMovingComparisonReturn.lean), [CoilControl.Newton.MetricSheet.Comparison.full_tube](../../PlasmaLean/Design/CircularMovingFullTube.lean), [Construction.Flow.periodic_return_construction](../../PlasmaLean/Design/CircularMovingPeriodicReturn.lean), [Construction.Flow.Persist.periodic_data](../../PlasmaLean/Design/CircularMovingPeriodicData.lean), [Construction.Flow.uniform_return_construction](../../PlasmaLean/Design/CircularMovingUniformReturn.lean), [CoilControl.Newton.MetricSheet.compact_comparison](../../PlasmaLean/Design/CircularMovingCompare.lean), [Construction.Flow.analytic_return_construction](../../PlasmaLean/Design/CircularMovingTuned.lean), [Construction.Flow.pinned_return_construction](../../PlasmaLean/Design/CircularMovingPinned.lean), [Construction.Flow.physical_return_construction](../../PlasmaLean/Design/CircularMovingActual.lean), [CoilControl.Newton.moving_large](../../PlasmaLean/Design/CircularMovingLarge.lean), [Construction.Flow.moving_return_construction](../../PlasmaLean/Design/CircularMovingDrop.lean), [Construction.Flow.Persist.moving_stack](../../PlasmaLean/Design/CircularMovingStack.lean), [CoilControl.Newton.metric_match](../../PlasmaLean/Design/CircularMovingMetricMatch.lean), [CoilControl.Newton.surface_match](../../PlasmaLean/Design/CircularMovingTarget.lean), [CoilControl.Newton.moving_match](../../PlasmaLean/Design/CircularMovingMatch.lean), [CoilControl.pencil_match](../../PlasmaLean/Design/CircularGapPencilMatch.lean), [Persist.positive_normal_growth](../../PlasmaLean/Design/CircularWallPositiveMass.lean), [coercive_shell_endpoints](../../PlasmaLean/Design/CircularWallCoerciveShellEndpoints.lean), [Persist.CurvedFace.inner_control](../../PlasmaLean/Design/CircularWallInnerControl.lean), [outer_shell_endpoints](../../PlasmaLean/Design/CircularWallOuterShellEndpoints.lean), [direction_shell_endpoints](../../PlasmaLean/Design/CircularWallDirectionShellEndpoints.lean), [sample_shell_endpoints](../../PlasmaLean/Design/CircularWallSampleShellEndpoints.lean), [flux_shell_endpoints](../../PlasmaLean/Design/CircularWallFluxShellEndpoints.lean), [rate_shell_endpoints](../../PlasmaLean/Design/CircularWallRateShellEndpoints.lean), [compatible_shell_endpoints](../../PlasmaLean/Design/CircularWallCompatibleShellEndpoints.lean), [energy_shell_endpoints](../../PlasmaLean/Design/CircularWallEnergyShellEndpoints.lean), [bulk_shell_endpoints](../../PlasmaLean/Design/CircularWallBulkShellEndpoints.lean), [path_shell_endpoints](../../PlasmaLean/Design/CircularWallPathShellEndpoints.lean), [Persist.minimum_bulk_limit](../../PlasmaLean/Design/CircularWallMinimumBulkLimit.lean), [Persist.CutTests.iff_moments](../../PlasmaLean/Design/CircularWallCutEquivalence.lean), [Persist.LeastShell.compare_cuts](../../PlasmaLean/Design/CircularWallCutMoments.lean), [minimum_shell_endpoints](../../PlasmaLean/Design/CircularWallMinimumShellEndpoints.lean), [hodge_shell_endpoints](../../PlasmaLean/Design/CircularWallHodgeShellEndpoints.lean), [trial_shell_endpoints](../../PlasmaLean/Design/CircularWallTrialShellEndpoints.lean), [mapped_shell_endpoints](../../PlasmaLean/Design/CircularWallMappedShellEndpoints.lean), [Persist.MovedPair.two_cuts](../../PlasmaLean/Design/CircularWallTwoCutPair.lean), [moved_shell_endpoints](../../PlasmaLean/Design/CircularWallMovedShellEndpoints.lean), [reference_shell_endpoints](../../PlasmaLean/Design/CircularWallReferenceShellEndpoints.lean), [Persist.CoveredShells.clearance](../../PlasmaLean/Design/CircularWallClearance.lean), [covered_shell_endpoints](../../PlasmaLean/Design/CircularWallCoveredShellEndpoints.lean), [graph_shell_endpoints](../../PlasmaLean/Design/CircularWallGraphShellEndpoints.lean), [shell_endpoints](../../PlasmaLean/Design/CircularWallShellEndpoints.lean), [barrier_endpoints](../../PlasmaLean/Design/CircularWallBarrierEndpoints.lean), [weighted_accumulation](../../PlasmaLean/Design/CircularWallWeightedAccumulation.lean), [analytic_accumulation](../../PlasmaLean/Design/CircularWallAnalyticAccumulation.lean), [CanonicalTube.accumulation](../../PlasmaLean/Design/CircularWallAccumulation.lean), [wall_invariant](../../PlasmaLean/Design/CircularWallInvariant.lean), [wall_unique](../../PlasmaLean/Design/CircularWallUnique.lean), [wall_solve](../../PlasmaLean/Design/CircularWallSolve.lean), [translated_step](../../PlasmaLean/Design/CircularWallTranslatedStep.lean), [translated_wall](../../PlasmaLean/Design/CircularWallTranslations.lean), [ThreeRegions.graph_comparison](../../PlasmaLean/Design/CircularWallGraphComparison.lean), [ThreeRegions.domain_comparison](../../PlasmaLean/Design/CircularWallDomainComparison.lean), [oriented_endpoints](../../PlasmaLean/Design/CircularWallOrientedEndpoints.lean), [CurvedStack.graph_pair](../../PlasmaLean/Design/CircularWallGraphPair.lean), [CurvedFace.sweep_radius](../../PlasmaLean/Design/CircularWallSweepRadius.lean), [CurvedStack.vacuum_pairing](../../PlasmaLean/Design/CircularWallVacuumPair.lean), [CurvedStack.conserves](../../PlasmaLean/Design/CircularWallFrozen.lean), [path_energy](../../PlasmaLean/Design/CircularWallPathEnergy.lean), [motion_energy](../../PlasmaLean/Design/CircularWallMotionEnergy.lean), [curved_endpoints](../../PlasmaLean/Design/CircularWallCurvedEndpoints.lean), [pairing_energy](../../PlasmaLean/Design/CircularWallPairingEnergy.lean), [density_energy](../../PlasmaLean/Design/CircularWallDensityEnergy.lean), [thin_energy](../../PlasmaLean/Design/CircularWallThinEnergy.lean), [clock_energy](../../PlasmaLean/Design/CircularWallClockEnergy.lean), [straight_endpoints](../../PlasmaLean/Design/CircularWallStraightEndpoints.lean), [collar_energy](../../PlasmaLean/Design/CircularWallCriterion.lean), [WallFrame.extensions](../../PlasmaLean/Design/CircularWallFrameExtension.lean), [cylinder_extension](../../PlasmaLean/Design/CircularWallCylinder.lean), [paired_energy](../../PlasmaLean/Design/CircularWallEnergy.lean), [framed_endpoints](../../PlasmaLean/Design/CircularWallEndpoints.lean), [angled_endpoints](../../PlasmaLean/Design/CircularJumpEndpoints.lean), [angled_construction](../../PlasmaLean/Design/CircularJumpAngleConstruction.lean), [opposed_construction](../../PlasmaLean/Design/CircularJumpOpposedConstruction.lean), [alignment_construction](../../PlasmaLean/Design/CircularBadAlignment.lean), [endpoint_construction](../../PlasmaLean/Design/CircularBadEndpoints.lean), [zero_stack_construction](../../PlasmaLean/Design/CircularBadConstruction.lean), [drop_return_construction](../../PlasmaLean/Design/CircularJumpConstruction.lean), [lipschitz_return_construction](../../PlasmaLean/Design/CircularSixDependenceConstruction.lean), [solenoidal_return_construction](../../PlasmaLean/Design/CircularShellBalanceConstruction.lean), [trial_return_construction](../../PlasmaLean/Design/CircularShellTrialConstruction.lean), [shell_return_construction](../../PlasmaLean/Design/CircularShellConstruction.lean), [exterior_return_construction](../../PlasmaLean/Design/CircularSweepConstructionOuter.lean), [period_return_construction](../../PlasmaLean/Design/CircularSweepConserved.lean), [swept_return_construction](../../PlasmaLean/Design/CircularSweepConstruction.lean), [flanked_return_construction](../../PlasmaLean/Design/CircularSixOrdered.lean), [persistent_return_construction](../../PlasmaLean/Design/CircularSixConstruction.lean), [RotationSeries.step_six](../../PlasmaLean/Design/CircularSixStep.lean), [intersecting_return_construction](../../PlasmaLean/Design/CircularPersistIntersection.lean), [prepared_return_construction](../../PlasmaLean/Design/CircularPersistComplex.lean), [marked_return_construction](../../PlasmaLean/Design/CircularPersistExact.lean), [central_return_construction](../../PlasmaLean/Design/CircularPersistDynamics.lean), [annular_return_construction](../../PlasmaLean/Design/CircularPersistAnnulus.lean), [twisting_return_construction](../../PlasmaLean/Design/CircularPersistTwisting.lean), [stable_return_construction](../../PlasmaLean/Design/CircularPersistConstruction.lean), [separated_trace_construction](../../PlasmaLean/Design/CircularAngleConstruction.lean), [uniform_current_construction](../../PlasmaLean/Design/CircularScaledConstruction.lean), [Cauchy.uniform_winding](../../PlasmaLean/Design/CircularUniformWinding.lean), [coincident_construction](../../PlasmaLean/Design/CircularCoincidentConstruction.lean), [small_current_construction](../../PlasmaLean/Design/CircularCurrentConstruction.lean), [current_construction](../../PlasmaLean/Design/CircularWindingConstruction.lean), [sheet_construction](../../PlasmaLean/Design/CircularStressConstruction.lean), [vacuum_collar_construction](../../PlasmaLean/Design/CircularCollarConstruction.lean), [local_vacuum_construction](../../PlasmaLean/Design/CircularCauchyConstruction.lean), [analytic_interface_construction](../../PlasmaLean/Design/CircularSmoothConstruction.lean), [approximation_reduction](../../PlasmaLean/Design/CircularTubeReduction.lean), [tube_reduction](../../PlasmaLean/Design/CircularShearReduction.lean), [prepared_reduction](../../PlasmaLean/Design/CircularIterationReduction.lean), [StepData.improve](../../PlasmaLean/Design/CircularFrameImprove.lean), [RotationSeries.quadratic](../../PlasmaLean/Design/CircularCorrectionQuadratic.lean), [RotationSeries.scaled](../../PlasmaLean/Design/CircularRotationScaled.lean), [exact_germ_reduction](../../PlasmaLean/Design/CircularExactGerm.lean), [density_germ_reduction](../../PlasmaLean/Design/CircularDensityGerm.lean), [graph_germ_reduction](../../PlasmaLean/Design/CircularGraphGerm.lean), [analytic_circle_reduction](../../PlasmaLean/Design/CircularCircleReduction.lean), [analytic_flow_construction](../../PlasmaLean/Design/CircularPicardConstruction.lean), [section_construction](../../PlasmaLean/Design/CircularRigidConstruction.lean), [diophantine_construction](../../PlasmaLean/Design/CircularGermConstruction.lean), [ImmersedSeed.selection](../../PlasmaLean/Design/CircularGermSelection.lean), [Surface.selection](../../PlasmaLean/Design/CircularSlitSelection.lean), [MetricData.selection](../../PlasmaLean/Design/CircularMetricSelection.lean), [Seed.analytic_selection](../../PlasmaLean/Design/CircularPowerSelection.lean), [Seed.select](../../PlasmaLean/Design/CircularPrepareExistence.lean), [LocalFamily.select](../../PlasmaLean/Design/CircularLiftSelection.lean), [Regular.next_error](../../PlasmaLean/Design/CircularTransportNext.lean), [Newton.cohomology](../../PlasmaLean/Design/CircularModeCohomology.lean), [Scheme.select](../../PlasmaLean/Design/CircularNewtonSelection.lean), [select_graph](../../PlasmaLean/Design/CircularTiltSelection.lean), [select_period](../../PlasmaLean/Design/CircularBridgeSelection.lean), [select_drop](../../PlasmaLean/Design/CircularDropSelection.lean), [select_stack](../../PlasmaLean/Design/CircularGapSelection.lean), [stack_pressure](../../PlasmaLean/Design/CircularStackPressure.lean), [cartesian_pressure](../../PlasmaLean/Design/CircularCartesianPressure.lean), [winding_pressure](../../PlasmaLean/Design/CircularBundlePressure.lean), [azimuthal_wires](../../PlasmaLean/Design/CircularWireRound.lean), [linked_wires](../../PlasmaLean/Design/CircularWirePressure.lean), [linked_filaments](../../PlasmaLean/Design/CircularMeridianFilaments.lean), [sheet_to_filaments](../../PlasmaLean/Design/CircularCoilFilaments.lean), [sheet_to_sources](../../PlasmaLean/Design/CircularCoilPassage.lean), [maxwellian_construction](../../PlasmaLean/Design/CircularNestedExit.lean), [regular_fraction](../../PlasmaLean/Design/CircularRegularFraction.lean), [cell_fraction](../../PlasmaLean/Design/CircularFraction.lean), [cell_contact](../../PlasmaLean/Design/CircularCellContact.lean), [maxwellian](../../PlasmaLean/Design/CircularMaxwellian.lean), [forced_limit](../../PlasmaLean/Design/CircularLinearEnergy.lean), [combined](../../PlasmaLean/Design/CircularAlphaCurrent.lean), [joint](../../PlasmaLean/Design/CircularAmbipolar.lean), [with_renewal](../../PlasmaLean/Design/CircularRenewal.lean), [with_passages](../../PlasmaLean/Design/CircularPassage.lean), [with_windings](../../PlasmaLean/Design/CircularWinding.lean), [scaled_steady](../../PlasmaLean/Design/CircularScaledLosses.lean), [ratio_test](../../PlasmaLean/Design/CircularEdgeRatio.lean), [radiation_test](../../PlasmaLean/Design/CircularEdgeFloor.lean), [steady_large_field](../../PlasmaLean/Design/CircularSteadyHeat.lean), [power_margins](../../PlasmaLean/Design/CircularHeatMargins.lean), [pressure_differential](../../PlasmaLean/Design/CircularPressureDifferential.lean), [pressure_quadratic](../../PlasmaLean/Design/CircularPressureQuadratic.lean), [corner_graphs](../../PlasmaLean/Design/CircularCornerGraphs.lean), [path_pressure](../../PlasmaLean/Design/CircularPathPressure.lean), [selected_path](../../PlasmaLean/Design/CircularPathPrimitive.lean), [anchor_net](../../PlasmaLean/Design/CircularAnchorDensity.lean), [anchor_section](../../PlasmaLean/Design/CircularPhaseRamp.lean), [pressure_regularity](../../PlasmaLean/Design/CircularPressureRegularity.lean), [pressure_chart](../../PlasmaLean/Design/CircularPressureChart.lean), [uniform_pressure](../../PlasmaLean/Design/CircularUniformPressure.lean), [viscosity_pressure](../../PlasmaLean/Design/CircularViscosityPressure.lean), [angular_response](../../PlasmaLean/Design/CircularAngularResponse.lean), [strong_response](../../PlasmaLean/Design/CircularStrongResponse.lean), [pressure_ae](../../PlasmaLean/Design/CircularPressureAE.lean), [critical_expansion](../../PlasmaLean/Design/CircularCriticalExpansion.lean), [exterior_pressure](../../PlasmaLean/Design/CircularExteriorPressure.lean), [period_constraint](../../PlasmaLean/Design/CircularPressureLaw.lean), [balanced_traces](../../PlasmaLean/Design/CircularBalancedTraces.lean), [core_obstruction](../../PlasmaLean/Design/CircularCoreObstruction.lean), [IrrationalTorus.pressure_trace](../../PlasmaLean/Design/CircularPressureTrace.lean), [confined_construction](../../PlasmaLean/Design/CircularConfinedConstruction.lean), [joint_construction](../../PlasmaLean/Design/CircularJointConstruction.lean), [separated_torus_construction](../../PlasmaLean/Design/CircularTorusConstruction.lean), [radial_width_construction](../../PlasmaLean/Design/CircularWidthConstruction.lean), [thermal_band_construction](../../PlasmaLean/Design/CircularThermalConstruction.lean), [birth_pulse_construction](../../PlasmaLean/Design/CircularBirthConstruction.lean), [reduced_drift_construction](../../PlasmaLean/Design/CircularReducedDrift.lean), [energy_band_construction](../../PlasmaLean/Design/CircularEnergyBand.lean), [PeakBand](../../PlasmaLean/Design/CircularPeakBand.lean), [stable_axis_construction](../../PlasmaLean/Design/CircularStableConstruction.lean), [circle_theorem](../../PlasmaLean/Design/CircularCircleTheorem.lean), [MagneticTwist.moving_corrections](../../PlasmaLean/Design/CircularMovingCorrections.lean), [residual_bounds](../../PlasmaLean/Design/CircularResidualBounds.lean), [MagneticTwist.stable_of_step](../../PlasmaLean/Design/CircularStageReduction.lean), [StepProblem.circle](../../PlasmaLean/Design/CircularAdvance.lean), [Flow.MagneticTwist.correctable](../../PlasmaLean/Design/CircularFirstStep.lean), [CircleEquation.FrameStep.cut_bound](../../PlasmaLean/Design/CircularCutBound.lean), [Flow.MagneticTwist.small_twist](../../PlasmaLean/Design/CircularSmallTwist.lean), [Flow.MagneticTwist.stable_of_circle](../../PlasmaLean/Design/CircularConjugacy.lean) (conditional), [Flow.MagneticTwist.finite_turns](../../PlasmaLean/Design/CircularFiniteTurns.lean), [Flow.MagneticTwist.annulus](../../PlasmaLean/Design/CircularAnnulus.lean), [Construction.magnetic_twist_construction](../../PlasmaLean/Design/CircularMagneticTwist.lean), [Flow.MagneticTwist.normal_form](../../PlasmaLean/Design/CircularNormalForm.lean), [Construction.angular_construction](../../PlasmaLean/Design/CircularAngular.lean), [Flow.HasAngularMean.phase_bound](../../PlasmaLean/Design/CircularPhase.lean), [Construction.maximum_action](../../PlasmaLean/Design/CircularMaximum.lean), [Construction.action_barrier](../../PlasmaLean/Design/CircularBarrier.lean), [Construction.prescribe_change](../../PlasmaLean/Design/CircularQuadratic.lean), [Construction.selected_stationary](../../PlasmaLean/Design/CircularAction.lean),  [Construction.circular_target, stationary and negative_response](../../PlasmaLean/Design/CircularTarget.lean) |
| Audit evidence | [Targeted axiom check](../../scripts/check_circular.lean). Physical-model adequacy unaudited. |
| Last updated | 29 December 2026 |

## Give the single thick circular winding lemma with its uniform limit

Collect the Cartesian current, half-plane cut, weak solenoidality, global field bound, exterior vacuum field, inverse-cube far-field decay and exact disk average for a single winding. For a centre circle missing a compact set the whole tube eventually misses it, and the volume fields converge uniformly there to the filament field with the prescribed current, in fact in every finite jet norm.

## Identify the classical bulk equations and pointwise sheet tractions

For a twice differentiable mass trajectory with C² representatives of the plasma displacements and C¹ vacuum variation, the weak time-tested equation is equivalent to the bulk momentum equation almost everywhere and the pointwise pressure balances on both sheets. Splitting the magnetic variation into a C¹ field and a gradient avoids an extra derivative on the equilibrium magnetic field.

## Prove the edge mass and derivative bounds for the exponential smoothing kernel

The normalized exponential kernel has a smooth averaged profile over a bounded open set with a two-sided rolling ball radius larger than the smoothing radius. The positivity set is the open thickening. Upper and lower bounds on its approach to zero give the tail estimates needed for the logarithmic momentum scale.

## Use the positively oriented coordinates in the fixed-wall existence theorem

The nested tori belong to fixed collars where the physical field advances in geometric azimuth. Apply AxisAudit.CenteredPair.slopes to the centred pair, core vacuum field and orientation from VesselFamily to obtain the straight equation and the polar limits for those same coordinates.

## Identify the measured rotational transform with the positive-speed straight slope

The reference speed is 2 minus cosine on the unit circle. A compactness argument preserves positivity under uniform value errors in a smaller tube. Both realized tori solve the differential equation with the measured rotation numbers in the same coordinates, retaining both physical-time limits, the unit-circle winding convention, the centred solids and both meridional periods.

## Prove the cumulative heat bounds and the unique crossing on every quiet core cell

For densities from 0.9 through 1, the homogeneous controller extracts more than 90 percent of the conversion energy on every prefix, and their cumulative energies coincide just once between three and eight seconds. Integrating the stipulated channels of a metered solution proves the balance, bounds and crossing on every positive finite cell in the undisturbed core. Extending this claim to the whole vessel requires separate estimates on the layers.

## Realize the smooth pulse with the logarithmic momentum scale under explicit layer estimates

The cold-end cutoff converts mass and derivative estimates into a smooth compact launch of all six populations with exact charge, current, momentum and pressure moments. One width threshold works at every sufficiently large dilation. In the undisturbed gas the radial packet is recovered. The estimates on the mollifier, spatial stress and current remain hypotheses of this theorem.

## Relate the pressure controller to burn, converted energy and thermal cooling

Integrate the exact controller law and identify the change in electron and slow-helium energies. For the calibrated homogeneous histories, bound the burn and fast-ion pressure from below on every prefix of the pulse, and quantify the lag between pressure production and conversion. These are local inputs to the whole-vessel comparison.

## Assemble the matched six-species pulse data under spatial interface bounds

Use flat pressure, current and stress against moderately growing packet derivatives to extend across the support boundary. The spatial assembly produces compact smooth neutral data with the prescribed Maxwell-weighted current, six-species moments and a common integrated particle cap. The regularity and pointwise bounds on the spatial input remain hypotheses here.

## Include the general wall estimate and the full weak evolution in the headline

The fixed-wall family now carries the estimate for arbitrary nearby traces in the original fixed vessel, before the coil thickness is chosen. For the actual equilibrium one linear evolution provides the intrinsic domain, normal traces, generator, uniqueness in the scalar time-distribution class, the sharp 2 C μ estimate, time-tested tensor tractions and the neutral motion.

## Prove the fixed-wall estimate for arbitrary one-sided traces

Test the full unprojected flux equations with gradients of flattened defining functions. Tau Ceti supplies the almost-everywhere level-set result that makes the bulk Dirichlet cost vanish. Fourier density now forces the product of each height with both normal components to vanish almost everywhere. Consequently tangential projection leaves the loads unchanged, and the wall estimate with the outward second fundamental form and the original C holds for every nearby set of four C¹ traces.

## Use a single evolution for the generator, stresses, observed solution and neutral motion

For all positive masses and exponents, the single group has the intrinsic domain, both Green trace identities, the generator with tensor conditions, uniqueness in the time-distribution class, and the sharp estimates. A core-directed velocity produces exact linear displacement growth with vanishing heights and strains. This records the limit on what the conserved energy controls.

## Use intrinsic curvature for wall perturbations without curl assumptions

The wall estimate holds for four arbitrary C¹ tangential traces in the prescribed neighbourhood. The proof uses their surface derivatives and the outward second fundamental form directly. No differentiability, curl or divergence condition is imposed on extensions in the adjacent volumes. Both the coercive and half-order estimates retain the fixed wall and original constant.

## Join the full weak linear Cauchy theorem, normal estimates and stresses

One evolution and one labelling now give the intrinsic form domain, the unique time-distribution solution for every initial pair, agreement with the group, the physical energy and magnetic and pressure estimates with the exact trace constant, and the time-tested stress identities.

## Realize calibrated Maxwell data and match the unperturbed fuel exactly

Use the normalized radial zone packets to realize the same number, charge, momentum, current, stress and Maxwell weight in three actual seed distributions. At unit scale the unperturbed radial normalization is exactly 32, and at zero current and stress correction the original launch is recovered. A quantitative estimate controls the nonzero stress correction.

## Prove uniqueness directly in the time-distribution formulation

Test the scalar second-order equation against every form-domain vector and every compactly supported smooth temporal function. Tau Ceti's du Bois-Reymond theorem upgrades the distributional derivative of the adjoint velocity to a strong derivative. The exact equivalence with the first-order group gives existence and uniqueness among displacements continuous in the form norm and continuously differentiable in the mass norm.

## Identify the time-tested stress tensors and Green normal tractions

Each of the three physical responses has square-integrable rows and the prescribed distributional row divergence. Their normal boundary actions agree with the four continuous half-order pressure functionals, with the signed jumps at both interfaces. The stress and pressure statements hold for the same time-tested displacement and acceleration.

## Give the reference fillings before any choice of coils or vessel

Every admissible enclosing pressure torus in the reference tube bounds a labelled solid torus. The same statement applies to any outer witness of the cancelling return construction. On both reference suspensions the solid fillings may have the prescribed unit circle as centre line. The conclusions require only the original radial separation bounds.

## State unrestricted lift independence in the single finite-coil theorem

Each prescribed pair of collars gives the strict minimum for data through every common lift at the same height threshold. The named lift may be made arbitrarily small, while neither comparing lift in the flux equivalence and transfer clause has a numerical size restriction. Both signed currents, all the fixed-wall conclusions and strictness concern the very same coil family.

## Prove strict minimality for data described through every common lift

For each fixed choice of collars, use the same smallness threshold on the graph heights to compare every common lift. Relabelling through the named lift gives the exact same physical data and energy. Zero excess forces both heights to vanish and all three physical magnetic fields and both densities to agree with equilibrium almost everywhere, without constraining the interior coordinates.

## Recover the exact two C mu estimate for the normal traces

Use the original half-order Fourier weight in each finite sum before passing to the completion. This gives the wall estimate with the very same wall constant C on the physical heights and, along the linear evolution, the factor 2 C μ times the conserved energy less the instantaneous kinetic term. The bound on the stronger sequence norm remains valid.

## Choose one uniform physical tolerance for three actual kinetic densities

For every triple of compact continuous spherical probability packets with positive masses a single tolerance works down to arbitrarily cold scales. Under the scaled current and relative stress bounds, the three continuous nonnegative distributions have the prescribed counts, neutrality, rest momentum, current and stress, with support and maximum bounds. The radial coefficients are smooth and strictly positive through zero scale.

## Remove all size restrictions in the transfer between two common lifts

For the globally solenoidal finite-energy magnetic field of the coil construction, any two common lifts with the same interface data produce the same three physical regions. Their closed-form flux constraints agree. Every field and mass trial admits a relabelling preserving all five physical fields, the total and internal energies and the density error. The only size bound used for integrability follows from compact support, with no prescribed upper limit.

## Give the four time-tested pressures as continuous half-order duals

The residuals factor through normal heights. For every smooth time test, the four one-sided pressure functionals act continuously on the full half-order trace spaces, with the two signed pressure jumps and the three regional work identities. The Fourier estimate uses the reference labels and applies to all half-order data.

## Characterize the closed displacement domain in both directions

The completed form domain is exactly the space with distributional divergence and frozen variations in L² in each cell, with common half-order Green normal traces. For sufficiency, subtract the common trace lift, approximate the remainder by inward convolution, and pass to a weak limit using uniform bounds in the graph norm. No boundary reflection lemma or auxiliary density hypothesis is required.

## Compare the moments of large lifts without interpolating through the plasma

Agreement of the two maps along a sheet makes the difference of the two pullbacks tangentially zero. Pair against the physical area normal, apply Gauss, extend the difference by zero, and pass to global orthogonality. On a common image of a cell this yields equal moments for every test that is closed in the image and C¹ up to its boundary, under the stated zero-boundary condition.

## Differentiate the inward-shifted regularization of a displacement

For the zero-trace remainder, extend the weak transport identity to all C¹ tests through the boundary. Shift the convolution centres along an inward field and prove compact interior support, C¹ regularity and exact formulas for the divergence and the derivative along the magnetic field, including the derivatives of the inward shift.

## Combine the centred solid tori, physical wall estimates and normal traces

The signed finite-coil theorem now gives the centred analytic pair and both reference and corrected solid pressure regions. Choose the wall and its uniform C² neighbourhood before the winding. Each corrected configuration has the physical area L² flux bounds and a globally solenoidal finite-energy field. Its energy group includes the strong generator characterization and the two Green trace identities with equality of every measured Fourier coefficient.

## Choose both fillings with the given unit circle as centre line

Use a boundary-fixing homeomorphism of each planar disk, continuous in the azimuth. Both labelled embedded solid tori have the same specified parametrized centre line, the reference circle, while all boundary labels, rotation readings and strict nesting are preserved.

## Check the complete field and the actual physical L² flux conditions

The full corrected field is globally solenoidal and square-integrable through the winding and both sheets. On the two actual charts, L² volume variations with the prescribed three regional moments of physical L² heights satisfy both wall bounds and the two Fourier summability conclusions without a choice of smooth representatives.

## Prove uniform fixed-wall coercivity for C² perturbations and physical L² heights

From the reference stack and its fixed buffer, choose one perturbation radius. All C² changes of coordinates of that size fixed off the wall and all sufficiently close C¹ tangent traces, curl-free on the faces, retain the wall inequalities with the same constant. Prove this for tests in chart coordinates and for physical area densities and three volume fields on the open cells, including summability of both half-order norms.

## Identify both chosen magnetic regions and both pressure regions as solid tori

For the same pair with rotation measured about the unit circle in a bounded ambient region, obtain labelled solid tori and retain every original conclusion. Prove the result on each reference and corrected pressure sheet as well. The open regions, their closures and their frontiers have the respective standard disk products and boundary tori.

## Pair compactly supported weakly closed forms against global solenoidal fields

A compactly supported weakly curl-free L² field in three-space is orthogonal to every distributionally solenoidal L² field. Smooth by spatial convolution, normalize a Poincaré primitive to zero in the connected exterior of a large ball, then pass to the strong L² limit. This step allows jumps of tangential magnetic field across current sheets.

## Fill bounded toroidal cores with their actual boundary labels

A positive-radius embedded cylindrical torus with bounded, nonempty core bounds a solid torus. Use a disk isotopy to close the meridian family after one turn. A single closed embedding of Tau Ceti's solid torus sends the open disk product to the core, its range to the closure, and the prescribed boundary coordinates to the given torus map.

## Obtain uniform interior shifts and tangential cutoff estimates

Move the whole closure of either plasma cell inward by a differentiable vector field with room for convolution at the same scale. Build compact interior cutoffs tending locally to one and bound their derivatives along the magnetic field independently of strip width.

## Identify the regions of arbitrary common lifts by local separation

Two ambient homeomorphisms agreeing on an embedded torus give the same image of its nonempty bounded core. If two such regions were disjoint they would fill both local sides, contradicting exterior accumulation for their bounded union. No displacement or derivative bound enters this argument.

## Control the pulled loads uniformly for small C² changes of the surfaces

For a twice continuously differentiable change of coordinates fixed off the wall, transfer the physical energy tests using the Jacobian and inverse derivative. Control both tangential coefficients and their first derivatives from uniform smallness of the physical trace errors and the first two derivatives of the displacement.

## Construct defining functions and tangency bounds on both plasma regions

Build C² defining functions for the physical core and the two-sided shell. Their derivatives are nonzero on the frontier, and the directional derivative along the equilibrium field is bounded near the boundary by a constant times the absolute defining function. This supplies the boundary input to graph approximation.

## Keep compact support, physical labels and square-integrable coercivity in the fixed-wall theorem

Choose strict bounds for the reference traces with the vessel before the winding. For every admissible thickness in the family, retain the compact support of the labelling map inside the wall and its two exact normal-graph charts. The same coercivity constant works for all square-integrable heights with finite-energy tests on these sheets.

## Extend fixed-wall coercivity to measurable heights on the corrected sheets

On both physical faces any square-integrable heights satisfying the finite-energy tests have convergent weighted Fourier sums and satisfy the same wall lower bounds. Use the quantitative trace gaps to build both transported frames. Choose the two strict curvature weights to work also on the reference stack.

## Identify the boundary of a core and follow its meridians

Identify the whole frontier from a point in the core and boundedness, including both corrected faces. Extend each meridian to a planar disk at one angle by Schoenflies and construct a continuous family of ambient homeomorphisms following the labelled curves for a full turn. The proof that the disks close up to a solid torus is separate.

## Transport tangent frames at twice differentiable surfaces

For a C² change of coordinates, prove regularity and nondegeneracy of the surface Jacobian and the moved unit normal, and transport two independent tangent fields to a periodic C¹ frame on the reference chart. The result uses the physical area ratio in the pulled surface fluxes.

## Realize every pair of half-order normal traces and reduce the domain converse to interior approximation

The normal traces of the completed displacement space cover the two weighted half-order spaces. A canonical linear lift minimizes shifted energy for prescribed traces. Subtracting it reduces the converse distributional domain implication to bounded local approximation of zero-normal states separately in each region.

## Extend all three closed-test wall estimates to arbitrary square-integrable angular heights

The two gradient tests on each interface recover the full weighted half-order costs. Fourier truncations satisfy all three closed tests with energy allowance converging to the prescribed energy. The sharp lower and half-order estimates pass to L² heights, with explicit summability and both continuous curvature terms, for each pair of pulled frames with the smooth wall bound.

## State the analytic reference conjugacy and both Diophantine conventions

For every InteriorSeed the twist chart and lifted return are analytic on a band. Its analytic degree-one invariant parametrization has angular derivative between one half and three halves and obeys the exact rigid-shift equation. The physical transform and the normalized section shift satisfy the same integer-distance bound. The radian shift satisfies the exponential chord bound.

## Bound the physical energy of independent Fourier lifts at the two sheets

Each finite weighted Fourier label has a compactly supported C² vector lifting near the selected physical interface with zero trace on the other. Its H¹ cost is controlled by the half-order Fourier mass. The graph norm is bounded directly in terms of unprojected volume costs, so this construction controls the completed energy norm.

## Recover weighted half-order regularity from two directional tests on L² labels

The periodic Fourier projections converge in the full angular L² space. Directional estimates from two spanning tangential densities with C¹ coefficients imply summability of the weighted half-order series by finite Fourier duality. This implication needs no initial differentiability of the height.

## State the prescribed strict minimum and every admissible collar in the signed headline

The joint family now states the signed cancellations, full exterior finite energy and the minimum for each fixed admissible pair of normal collars. It also states that any two lifts of the same heights of size at most one quarter give the same admissible physical fields, and all trials transfer with the same masses and excess. The constants, charts and wall are those of the same corrected equilibrium.

## Extend the reference wall bound to C¹ field traces at unchanged constants

All four pulled tangential densities can be smoothed simultaneously at half the original trace tolerance. The induced error in the three closed-test bounds tends to zero with the smoothing scale. Passing to the limit gives the original wall constants for C¹ multipliers, still with smooth heights at this step.

## Transfer all physical trial data between small common lifts

Two common lifts with identical sheet values and size at most one quarter have the same physical regions. Closed-test periods and admissibility transfer in both directions. For every trial the other lift represents the same three fields, both masses, energy excess, internal contribution and density distance. First variations remain tied to the chosen lift.

## Control the surface work for C¹ tangential multipliers

A periodic C¹ multiplier can be smoothed at a cost tending to zero in the value and derivative bounds. Dominated convergence for each fixed closed test recovers the original half-order estimate and its constant. This removes the extra derivative of a multiplier used only to construct the smooth test extension.

## Identify all necessary distributional strains and build bounded Fourier liftings

The distributional curls and divergences of both mass states agree with the energy observables on every completed displacement. The two normal traces agree on the common face and both satisfy half-order summability. Weak compactness reduces the converse to bounded approximation in energy, with a uniform vector extension estimate for finite Fourier sums.

## Fix the Euclidean collar lifts and prove the sharp physical minimum and equality case

Each fixed disjoint pair of Euclidean normal collars around the corrected pressure surfaces gives one explicit linear lift, prior to choosing the height tolerance. The sharp comparison controls arbitrary admissible masses and subtracts the squared distance from the minimizing vacuum. Equality is equivalent to zero heights and unchanged data, with the field and mass equalities understood almost everywhere.

## Approximate C¹ torus multipliers uniformly with their first derivatives

Compactness on one enlarged angular cell gives uniform continuity on the whole cover. The same mollification of a periodic C¹ function and its derivative now gives a smooth periodic approximation in the uniform C¹ norm. This supplies a missing approximation step for the wall estimates.

## Prove exact opposite signed sheet currents after finite-coil correction

The two reference signs are certified in the moved tangent and normal frames. Pulling back the two one-sided vacuum forms and applying Gauss against the angular one-form gives zero core circulation and identical oriented shell readings at all azimuths. With zero exterior period the actual jumps divided by permeability are I and −I, with 0 < |I| < τ on every sufficiently thin corrected configuration.

## Separate the two weak sheet traction balances on the full linear energy domain

Polarization of the physical form and the vacuum projection gives the operator equation as two normal traction balances and independent tests on the three regions. Pure tangential tests do no boundary work. Compact time tests yield both identities for arbitrary finite-energy trajectories. These equalities of boundary actions leave their Sobolev dual norm estimates as a separate question.

## Read both unit-circle transforms on global physical field lines

The signed azimuthal clock gives actual field lines defined for all real time through arbitrary points on the selected tori. Both time directions yield the irrational rotation limit and the same lower bound in absolute value. The full meridional periods are zero in the physical angular coordinates.

## Select one conducting vessel and the unit-circle tori before all small tube radii

The common vessel, wall offset, trace margins, energy constant and two seed transforms precede the winding circles and their thickness. For each sufficiently small radius the tubes are mutually disjoint and miss the closure of the vessel. The two physical frames, the failure of rotational invariance of the unscaled strength, both unit-circle readings, the linear flow and the finite comparison hold on the same corrected field.

## Identify the ideal generator domain and normal traces of all energy displacements

The strong derivative exists exactly on the operator domain times the embedded form domain. Compact time averages satisfy the operator equation. Every completed displacement has two L² angular heights. Green identities recover their signed normal traces on the core and shell and identify each Fourier coefficient with the corresponding weighted coefficient in the evolution. This is distinct from the converse characterization by distributional data alone.

## Fix the unit circle in the two transforms and quantify persistence over nearby vacuum fields

The angular lift uses the polar coordinates of (R−1,z) and has winding numbers (1,0). Both bounded regions contain the unit circle. On one compact test set, uniform value closeness of any vacuum field suffices. The return section and dynamical hypotheses for both tori are derived inside the proof. The compact set and error tolerance are available before coil selection.

## Derive the along-field rate obstruction for straight material labels

The material equation projected on the transported shell field gives the exact parallel pressure derivative. For a prepared solution retaining straight labels the along-field derivative of the shell density change must vanish on the time germ. Differentiating at launch yields a further necessary test on the first rate. This constrains a restricted family of motions.

## Integrate the cold radial layer density against the five kinetic observables

The density is a scaled radial profile times a monopole, dipole and centred quadrupole. Change of variables gives its count, charge, momentum, relativistic current and stress with the actual radial coefficients. These identities supply the pointwise kinetic moments. Simultaneous selection of the coefficients and the spatial stress construction remain separate steps.

## Integrate the angular drift and pressure correction on a radial spectrum

[Layer.Radial.stress](../../PlasmaLean/Design/CircularMovingGraphRelLayerQuadrupole.lean) identifies the exact directional second moment with its isotropic and traceless terms. The [fourth moment formula](../../PlasmaLean/Design/CircularMovingGraphRelLayerPolar.lean) gives the coefficient of two fifteenths by polarization and rotational symmetry. The dipole controls the first moment without changing the second.

## Prescribe neutral current and stress with nonnegative angular densities

[Matched.tolerance](../../PlasmaLean/Design/CircularMovingGraphRelMatchedTolerance.lean) solves the moment equations with zero momentum and an arbitrary prescribed current weighted by the local momentum scale. A common allowance for relative stress and this weighted current keeps each of the three angular densities between half and three halves of its mean throughout the support. The traceless stress uses six fixed algebraic slots without selecting eigenvectors. This is the pointwise algebraic step of the finite layer construction.

## Prove the cubic energy response to linear removal of support current

[Prompt.release_schedule](../../PlasmaLean/Design/CircularMovingGraphMaxwellPromptSchedule.lean) identifies the exposure with the time integral of the squared cumulative fraction of sheet current released. For a fixed positive switching time the two curved-sheet disturbance energies grow as the cube of time. [Prompt.layer_ramp](../../PlasmaLean/Design/CircularMovingGraphMaxwellPromptLinearSwitch.lean) gives each leading coefficient as the abrupt slope divided by three times the squared switching time. These energies use the prescribed Maxwell source alone.

## Separate the density, drift and pressure terms of a current layer

[Layer.shape](../../PlasmaLean/Design/CircularMovingGraphRelLayerShape.lean) uses an isotropic term, a dipole and a sum of trace-free quadratics. The moment and positivity proofs for preparing a current without a mass flow follow separately.

## Measure the initial growth of the normal electric field at both faces

[FirstFlux.fixed_normal](../../PlasmaLean/Design/CircularMovingGraphRelFirstFluxFixedNormal.lean) obtains two positive right derivatives of the physical field averaged on the original cuts. The divergence equation identifies the boundary reading through smooth interior probes. Charge neutrality at release and cancellation in the six local source terms give the exact relation to cumulative particle outflow.

## Impose the interior momentum equation on any finite test space

[Galerkin.project](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchGalerkinProjection.lean) corrects a moving outer trial on compact subsets of the open shell to solve the momentum equation on the span of any finite family of compactly supported tests. It retains launch velocity, acceleration, exact sheet pressure and the exterior clock. The two-sided time interval and derivative estimates can still depend on the tests.

## Measure the onset of kinetic export at both physical faces

[FirstFlux.sample](../../PlasmaLean/Design/CircularMovingGraphRelFirstFluxSample.lean) evaluates the actual source-corrected SI export of the six populations in the unperturbed sample. It gives both right derivatives for smooth radial moments, with simultaneous initial bounds on inward charge and outward kinetic energy. The interval is positive without an explicit duration.

## Compute the Maxwell response to a distribution of release times

[Prompt.mixture_energy](../../PlasmaLean/Design/CircularMovingGraphMaxwellPromptDelayedRelease.lean) determines both squared field increments to first order from the average age shared by two releases. The error is uniform in the release schedule and contains the square of the released fraction, including when this tends to zero. The estimate concerns superposition for the prescribed Maxwell source. The particle response needs further analysis.

## Solve the finite system of interior momentum tests at launch

[Galerkin.trajectory](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchGalerkinTrajectory.lean) solves the coefficient equation near zero for a prescribed finite list of test fields and compactly supported dual columns. The coefficients vanish through second order. The interval can depend on the list, and an exact interior solution would require additional control.

## Identify the launch jumps on both scaled physical interfaces

[FirstFlux.abundance_metered](../../PlasmaLean/Design/CircularMovingGraphRelFirstFluxLaunchPiece.lean) proves the two jumps for each of the six unperturbed particle equations. The transfer calculation scales with the area, using actual disjoint collars of the two moved interfaces. Preparation restricted to a finite list of moments need not prescribe the full launch law.

## Move the outer sheet with exact boundary pressure throughout a short interval

[Quadratic.outer_trial](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticInterval.lean) extends the density correction while preserving both initial time derivatives. Each collar admits motion in both time directions, exact vacuum pressure matching throughout a short interval, nonzero normal velocity at one label and zero acceleration at launch. Interior momentum balance away from the launch instant is still required for nonlinear dynamics.

## Match both pressure derivatives along a moving outer interface

[Quadratic.ballistic](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticStraight.lean) gives an actual path in each outer collar whose boundary image changes at every sufficiently small nonzero time. The pressure jump and its first two time derivatives vanish at launch. The [density correction](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticDemand.lean) required for exact pressure matching has the same vanishing derivatives. Bulk equations of motion remain separate.

## Differentiate cumulative release directly for bounded kinetic laws

[Surface.transfer_derivative](../../PlasmaLean/Design/CircularMovingGraphRelFirstFluxRightDerivative.lean) derives the right derivative of the actual cumulative export after subtracting interior sources. It uses smooth momentum cells, controlled transport errors and a compactly supported launch excess in the collar. For a radial observable the [spherical launch formula](../../PlasmaLean/Design/CircularMovingGraphRelFirstFluxRadialDerivative.lean) gives the density change times the area, the speed of light and a quarter of the speed-weighted moment. The proof needs no classical boundary trace.

## Verify the helium test with a Gaussian spectrometer and background subtraction

[BandPass.gaussian_comparison](../../PlasmaLean/Design/CircularMovingGraphRelDiagnosticBandGaussianComparison.lean) integrates the standard normal density over the reconstructed 500–1300 keV band. For positive resolution up to 100 keV, the actual conversion and fixed-source continuous slowing models give helium counts divided by measured neutron production below four and above seven milliseconds on the reference clock. The proof includes bounded readout and background errors. No claim about the calibration of an existing instrument follows.

## Control translation errors at nested interfaces and split the momentum balance

[Surface.slab](../../PlasmaLean/Design/CircularMovingGraphRelFirstFluxSlab.lean) bounds the discrepancy from the swept volume prediction when the inner launch has additional structure in a compact subset. A smooth velocity partition and [additive transfers](../../PlasmaLean/Design/CircularMovingGraphRelFirstFluxAdditive.lean) prepare the passage from these scalar estimates to the actual kinetic flux.

## Separate helium spectra in a single energy band with measurement and background errors

[BandPass.distinguish](../../PlasmaLean/Design/CircularMovingGraphRelDiagnosticBandCompare.lean) compares a measured helium count with local neutron production for the two slowing models on the same protected volume. Under the specified leakage, efficiency, timing and error hypotheses the apparent durations are below four and above seven milliseconds on the reference clock. [The hard-band test](../../PlasmaLean/Design/CircularMovingGraphRelDiagnosticBandHard.lean) compares zero with a positive count. The continuous drag law uses the actual birth spectrum at fixed source. These criteria are conditional on detector performance.

## Construct an outer velocity that makes both pressure derivatives adjustable

[Quadratic.spatial_moment](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticTilt.lean) uses a closed angular helix to average the surface normal. The velocity is supported in the chosen outer collar, moves the sheet at one label and has a strictly positive normal derivative along a chosen tangent direction everywhere. The [pointwise range](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticColumn.lean) then allows a normal strain and tangential shear to adjust both derivatives. The first two vacuum pressure derivatives are C³ as functions of the angles.

## Compare a local material balance with a probe moving at fixed velocity

[Probes.instant](../../PlasmaLean/Design/CircularMovingGraphRelFirstFluxInstant.lean) compares the time-averaged outward transfer and the launch mass observed using a translated test. The error depends on the difference between the material flux and the density times the chosen velocity. The argument applies to a scalar weak balance. To identify the full kinetic reading one still needs the velocity decomposition and passage to the limit.

## Prove that magnetic energy supplies the initial electric signal

[MeteredRun.energy_transfer](../../PlasmaLean/Design/CircularMovingGraphMaxwellPromptTransfer.lean) computes the signed change of the full magnetic energy in the physical vessel including the coil field. Its initial slope is the negative of the electric slope. The total electromagnetic slope vanishes. [MeteredRun.cross_transfer](../../PlasmaLean/Design/CircularMovingGraphMaxwellPromptCross.lean) shows that the interaction with the initial field cancels both positive squares at first order. The proof works with the actual bounded volume current at every admissible fixed dilation of at least one.

## Integrate the translated launch law and test the actual balance with a moving probe

[Ballistic charge and kinetic limits](../../PlasmaLean/Design/CircularMovingGraphRelFirstFluxReadings.lean) average over the launch velocities and retain the actual corrected area. [Translating probes](../../PlasmaLean/Design/CircularMovingGraphRelFirstFluxMoving.lean) use interval subdivision to test the weak balance. Comparison of the evolving material with the launch prediction requires a further estimate.

## Read the second pressure test from the prescribed vacuum motion

[Quadratic.strict_signal](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticBarrier.lean) gives a condition on an observed vacuum response for nonzero initial velocity of the form kx+c, assuming the smooth surface parametrization has that same velocity and zero initial acceleration. Any matching solution with a jointly C³ shell must then give strictly positive curvature of the logarithmic vacuum pressure somewhere at launch. Later tangential slip is allowed.

## Prove the one-sided swept volume formula on the two corrected surfaces

[Surface.translation](../../PlasmaLean/Design/CircularMovingGraphRelFirstFluxSweep.lean) identifies the first variation for a smoothed moving test by the integral of positive normal speed. Both [corrected surface charts](../../PlasmaLean/Design/CircularMovingGraphRelFirstFluxDevice.lean) have positive area and satisfy the required geometric conditions.

## Constrain the second pressure derivative of a moving material interface

[Quadratic.strict_pressure](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticConvex.lean) is a necessary condition on a solution with a jointly C³ shell path. For a surface velocity of the form kx+c, the logarithm of the material pressure has nonnegative second derivative at launch. On the positive pressure branch some label gives strict inequality whenever the affine motion is nonzero. The calculation admits arbitrary normal strain and shear.

## Bound the prompt wave power from pressure and one exterior field cap per sheet

[Prompt.power_bound](../../PlasmaLean/Design/CircularMovingGraphMaxwellPromptMinimum.lean) controls both initial energy slopes in the physical vessel. With magnetic cap M on the lower-pressure side and s equal to permeability times the pressure drop, the minimum trace jump is M − √(M² − 2s). The pointwise bound is attained by parallel traces. The two actual surface areas are positive and [coefficient_pos](../../PlasmaLean/Design/CircularMovingGraphMaxwellPromptPositive.lean) proves a strictly positive rate without any supplied cap.

## Determine the two launch fluxes from the six-species velocity law

[FirstFlux.signed_projection and kinetic_projection](../../PlasmaLean/Design/CircularMovingGraphRelFirstFluxProjection.lean) evaluate spherical half-space projections for arbitrary normals. Both density zones give the same initial distribution per electron. With the calibrated speed bounds, the excess charge flux is inward and kinetic flux outward at each face. These are launch coefficients. Identifying them with short-time limits requires evolution estimates.

## Measure the initial electric and magnetic signals in the physical vessel

[MeteredRun.first_wave_si](../../PlasmaLean/Design/CircularMovingGraphMaxwellPromptVessel.lean) gives the common slope in joules per second for the electric energy and the energy of the magnetic change from release. The slope is the normalized coefficient multiplied by the energy conversion. Only a short interval of interior support at each fixed winding is needed for this identity.

## Isolate the rotational exception to second-order rigidity of the two surfaces

[Visible translations](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchAlignmentVisible.lean) lift the convex hull estimates to both moving interfaces when every continuous rotation group preserving the hull also preserves the surface. Failure requires a continuous hull symmetry hidden by a nonconvex part of an interface.

## Quantify the absolute helium count from the instantaneous production rate

[Drag.absolute_lower](../../PlasmaLean/Design/CircularMovingGraphRelDiagnosticDragAbsolute.lean) estimates the count in any positive energy interval up to 1700 keV after the oldest necessary crossing. For a critical energy of 500 keV and a delay of at least 1.105 slowing times, the band from 350 to 1500 keV contains more than 0.454 times the physical slowing time times the instantaneous birth rate. This holds on each positive protected set with the pulse source fixed.

## Prove the two initial energy slopes for the nonlinear ten-second pulse

[MeteredRun.first_wave](../../PlasmaLean/Design/CircularMovingGraphMaxwellPromptPulse.lean) applies at each fixed length dilation at least one on the actual pulse. A uniform in time bound for its current in the energy space controls the Duhamel term, with no continuity assumption on that current. In the normalized coordinates each slope is the square of the length scale times one quarter of the two reference surface integrals of the squared magnetic jumps. The second quantity measures the magnetic difference from launch.

## Control congruent interface motions through second order for every convex hull

[LaunchTest.outer_hull_translation and inner_hull_translation](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchAlignmentBoundary.lean) show that the convex hull of a congruent interface agrees through order o(t²) with its translation by the common support velocity. This works even for continuous symmetries and arbitrary choices of the frame at each time. Minimization over hull symmetries also controls the affine matrix and offset.

## Separate measured helium readings using the actual pulse birth distribution

[Drag.drag_contrast](../../PlasmaLean/Design/CircularMovingGraphRelDiagnosticDragPulse.lean) uses the protected pulse's actual mark distribution and recovers the instantaneous neutron production marginal at every sampled age. The two zones can use different slowing times and critical energies. The count ratio stays above 1.180 for continuous drag and below 1.151 for discrete conversion even with bounded energy and count errors. The comparison fixes the source and does not recouple the plasma fields.

## Prove the initial wave energy slopes on the corrected two-interface winding

[Prompt.winding](../../PlasmaLean/Design/CircularMovingGraphMaxwellPromptWinding.lean) constructs the resolving measurements and traces for the actual corrected magnetic field with the stationary winding removed. The two jumps of the full field give the initial electric energy and magnetic difference energy slopes at reference scale for every continuous forcing in the energy space. Neither a detector family nor trace hypotheses have to be supplied by the user. This is a whole-space result in the normalized equations.

## Recover second-order translation without differentiability of the observed frames

[LaunchTest.outer_translation and inner_translation](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchPoseBoundary.lean) apply to congruent images near launch when the convex hull has discrete rotational symmetries. Even with no time regularity of the individual isometries, the surface agrees to order o(t²) in Hausdorff distance with translation by the common supporting velocity. A simultaneous estimate for the affine matrix and its offset holds modulo exact symmetry.

## Separate the conversion and continuous drag readings with independent detector errors

[Drag.mixture](../../PlasmaLean/Design/CircularMovingGraphRelDiagnosticDragMixture.lean) compares the two energy thresholds for measurable mixtures of bounded positive birth profiles monotone in age. With a 200 keV uncertainty and relative count errors up to seven percent, continuous drag gives a ratio above 1.180 after the specified ages are reached. [conversion_contrast](../../PlasmaLean/Design/CircularMovingGraphRelDiagnosticDragConversion.lean) places this ratio below 1.151 in the actual protected pulse at every positive time. The comparison keeps the birth law fixed.

## Restrict both derivatives of a rigid frame for an asymmetric interface

[LaunchTest.discrete_rigid_jet](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchSymmetrySecond.lean) treats every twice differentiable rigid frame realizing the initial observed motion. Its angular launch velocity generates an exact one-parameter symmetry of the original convex hull about a suitable centre. For a hull with no nonzero infinitesimal rotation symmetry, the frame has a single translation velocity and zero initial acceleration everywhere.

## Control the threshold crossing ages in the continuous helium drag model

[Drag.uniform](../../PlasmaLean/Design/CircularMovingGraphRelDiagnosticDragWindows.lean) bounds the times in the high and intermediate energy intervals for every birth in the supported spectrum and critical energies between 300 and 700 keV. From 1.10 slowing times onward both age intervals are available. These inequalities prepare a comparison of measured helium counts with the discrete conversion rule.

## Measure the two initial wave energies from the squared jumps on the launch sheets

[Prompt.Data.both](../../PlasmaLean/Design/CircularMovingGraphMaxwellPromptEnergy.lean) proves equal initial slopes for electric energy and the energy of the magnetic difference under continuous Maxwell forcing. In normalized units each slope is one quarter of the sum of the two squared magnetic jumps integrated over the interfaces. This version assumes smooth localized measurements resolving the launch state and both traces. Its directional proof cancels the regular bulk term by pairing antipodal rays and uses the spherical average of the normal speed. It gives no positive first order change in total energy from the two squares alone.

## Force one velocity on an entire set spanning the hull of a rigid interface

[LaunchTest.rigid_level_hull](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchTripleBoundary.lean) applies when each observed shape near launch is an isometric image, without assuming smooth choices of the isometries. Every supporting plane contains a label moving at one common initial velocity. Every farthest point from any centre has this velocity. The proof integrates over a family of probes for triples of points and takes a large-probe limit.

## Account for the thermal motion and inventory on the common reaction history

[Sample.Lineage.inventory](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyInventory.lean) identifies the cumulative reaction count at every physical time with fast and thermal populations. From conversion onward the same filtration gives the thermal motion and injection compensator for each tested momentum observable. The thermal density at fixed times uses the zero probability of conversion at exactly that time.

## Prove convex hull rigidity from a short observed affine motion

[LaunchTest.rotation_hull](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchOrbitRigid.lean) forces full convex hull symmetry for an observed one-parameter rotation near launch. The local moving-surface condition gives a second fundamental form identity even with tangential slip. Translating the necessary tests along the affine group makes every support function convex in time. Uniformly bounded widths imply a single translation velocity for the hull, and bounded orbits force it to be fixed.

## Keep the conversion and kinetic laws in a single physical filtration

[Sample.Lineage.simultaneous](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyLaboratory.lean) puts the kinetic and conversion martingales in the filtration revealing thermal motion progressively while retaining the incoming pair and neutron. Any integrable test of the reset momentum has compensator equal to its ash mean times the integrated physical fast hazard. The thermal energy multiplier is 22.5 keV.

## Realize the physical counters and daughter motions on one reaction history

[Sample.lineage](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogySample.lean) gives one physical history law with the measured fuel sinks, neutron and conversion marks and fast-ion densities at every time. It recovers the thermal path law by selecting earlier fast termination and retains the fast martingales when the incident pair and neutron are observed. The physical reaction count scales with the square of the length dilation.

## Restrict the initial acceleration of any observed affine interface motion

[LaunchTest.rotation_stagnation](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchAccelerationRotation.lean) and its companion results use zero launch acceleration on each closed cell. For a translated and uniformly scaled observed surface, nonzero second derivatives force positive scale acceleration with centre in the closed convex hull. The supporting-plane tests characterize that cone. Farthest-point tests also restrict slip and force stagnation at every farthest point for a rotation around the chosen centre. These conditions are necessary for a nonlinear solution.

## Recover protected fast helium counts from an energy threshold with instrument error

[threshold_response](../../PlasmaLean/Design/CircularMovingGraphRelDiagnosticThreshold.lean) separates the modeled helium populations with a single energy threshold despite bounded energy error. At 350 and 1500 keV the counts agree on all protected sampling regions for errors up to 200 keV. Independent relative count errors give explicit upper and lower bounds on the helium to neutron-production ratio. The estimates use the separated supports and zero initial helium of this model.

## Keep both reaction branches in one finite measure with their parent and neutron data

[Descendants.realized](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyUnion.lean) keeps the surviving fast and the converted helium histories in one finite measure. It preserves the two parent histories and the neutron mark, realizes the encounter and the conversion location, bounds kinetic energy given up in the reset, and retains the conditional thermal path law after revealing earlier data.

## Bound fast helium from instantaneous neutron production on every protected sampling region

[observe](../../PlasmaLean/Design/CircularMovingGraphRelDiagnosticVolumes.lean) bounds the ratio of fast helium inventory to local neutron production, both pointwise and integrated over arbitrary positive finite measurable samples in the protected regions, including mixtures. From two to ten seconds the bounds are 0.3325 and 0.3382 seconds. For the [diluted pulse](../../PlasmaLean/Design/CircularMovingGraphRelDiagnosticSample.lean) both the observation times and the bounds scale by k = a². The denominator is production inside the sample, distinct from an escaping neutron signal.

## Measure additional electron cooling compatible with the same saturated six-species source

[allowance](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteCoolingDevice.lean) covers the protected parts of both pressure zones. The activated controller can give up 111014.81896986 W/m³ to an extra loss through the same cold-electron replacement channel while the six local sources and total removal stay fixed. [measured](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteCoolingMeasured.lean) compares the core emission on the same physical record to the switch. Escaping fraction times field strength squared in tesla at most 0.89 suffices. The energy-only comparison allows 1.018. These are conditional thresholds and supply neither an opacity model nor a momentum-dependent radiative drag law.

## Separate the necessary boundary density from the nonlinear open-shell equations

[BoundaryCondition.criterion](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchBulkInterval.lean) characterizes solutions among outer collar motions agreeing on the outer material labels. One positive jointly C³ density at the boundary must equal the material inverse Jacobian, and momentum must balance in the open shell. [collar_reduction](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchBulkRealize.lean) realizes that density with prescribed transverse slip and isolates the unresolved interior equation.

## Reduce the matched nonlinear collar problem to the open-shell momentum equation

[reduce_solution](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchBulkReduce.lean) identifies the full moving-interface equations on an interval, in the class of matched outer collar motions with fixed core, with Piola balance in the open shell for each time. No wall or pressure condition remains on this class. Constructing a time-dependent solution of that interior equation remains open.

## Extend moving pressure balance to all admissible test fields

[Matching.full_work](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchWallFull.lean) extends the vacuum work identity to all wall-zero test fields C¹ near the closure. The cutoff uses the test value and an interior defining function, gives bounded first derivatives and is eventually the identity at each interior point. No further regularity of the vessel is required. Bulk momentum remains to be imposed.

## Derive all six physical kinetic equations and local reaction powers from one distribution

[controlled_six](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteReactionPulse.lean) supplies both daughter equations and four thermal equations with unrestricted momentum tests on the measured Maxwell fields, together with the helium paths. [The ten-second specialization](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteReactionNominal.lean) applies to each metered run with nonnegative coefficients. The two-body kernel on the actual densities is unchanged. For k = a², the two number thresholds scale by 1/k, the conversion frequency is 3/k, and the excess-power switch uses k² times the physical excess in normalized units. All four power channels are evaluated on this same distribution at every position and time.

## Realize a prescribed outer boundary path with exact nonlinear pressure balance

[match_path](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFiniteMatch.lean) realizes a smooth prescribed outer surface path and tangential first derivative data by a C³ shell motion supported in any specified outer collar. The inner region stays fixed. Near launch the vacuum preserves its periods and the pressure work balances for every C² wall-zero test. The bulk momentum equation is still required.

## Solve the outer pressure condition for the boundary inverse Jacobian near launch

[finite_response](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFiniteUnique.lean) gives the unique positive continuous inverse Jacobian on the outer surface for a prescribed smooth motion and each positive adiabatic exponent. The solution equals one at launch, is jointly C³ in time and angle and balances the nonlinear vacuum work against every admissible test at all sufficiently near times. Realizing the Jacobian by a motion and satisfying bulk momentum are separate problems.

## Place the measured pulses, transport scenarios and exact launch minimum on one device

[ten_second_common_device](../../PlasmaLean/Design/CircularMovingGraphRelSpatialCommonDevice.lean) fixes the preparation and radial sensor before the current tolerances, then supplies one winding with fixed-wall coercivity and a finite ideal energy comparison, unforced linear evolution, ten-second pulses, robustness, exit and spherical scenarios and uncut readings. The shared datum is the reference device. Scale thresholds and choices of weak solution keep the quantifiers of their respective statements.

## Recover a jointly smooth density for time-dependent vacuum work

[JointAction.density](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchJointVector.lean) represents the moving vacuum functional for all twice continuously differentiable periodic vector tests by one density jointly C³ in time and angle near launch. Fourier reconstruction uses the weight 1 + k₁¹⁰ + k₂¹⁰ and the two pure tenth translation derivatives. This identifies a time-dependent load for a prescribed motion. Solving the bulk evolution with that load remains separate.

## State the finite winding, two analytic tori and fixed-wall minimum in one theorem

[One finite-coil theorem](../../PlasmaLean/Design/CircularMovingGraphWallCoilMinimum.lean) keeps a common witness for disjoint thick windings, positive pressure, cancelling sheet periods, two strictly nested analytic tori, the physical second variation, finite normal-graph minimum and global unforced ideal linear group. The fourth-moment bound is stated with the seventh-moment regularity assumption. The proof places no lower bound on size from kinetic propagation.

## Factor finite vacuum work through the moving normal

[Tangential stationarity](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchStationaryTest.lean) at any admissible C³ chart shows the vacuum work depends only on normal motion. [Joint variations](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchJointAction.lean) also give a C¹³ operator family for a smooth clock and angular translation. The statements concern the current gap minimum and do not assume classical traces of a varying vacuum field.

## Join fast helium to its reacting parents and attach thermal histories at conversion

[A coupling](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyParents.lean) attaches the fuel pair and neutron mark using the observed alpha inlet. The two alpha martingales survive revealing those marks. [Thermal histories](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyThermal.lean) attach at the physical conversion outlet with the same time and position and the specified momentum reset. Full conditional laws throughout a joint five-track history remain separate.

## Prescribe the entire normal derivative at a compatible outer launch

[Angular initial data](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchTraceJet.lean) with C¹⁴ single-valued velocity determine a unique C⁵ scalar normal strain. A localized C⁵ lift realizes that strain with arbitrary prescribed C⁵ tangential components of the normal derivative. This is exact at the initial time and passes all first derivative tests. Interval existence remains open.

## Prove angular regularity of the shell field by its periods and Stokes

[The period criterion](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchShellHodge.lean) yields regularity of the pulled-back shell field in the volume norm. [Stokes](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFourierStokesTrace.lean) and [trace recovery](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchShellTrace.lean) give a C⁵ angular trace of the C¹ ambient field. All C¹⁴ reference velocities now meet the regularity assumption of the complete first boundary test.

## Reduce the predictor transport identity to metric and potential data

[Covariance of the Hamiltonian equations](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinAnchorPredictorCovariance.lean) preserves the selected square root. The transfer follows from the stated metric and potential transformation on the real torus. Its realization by the chosen analytic chart remains a separate step.

## Reconcile all measured helium launches with live and converted particles

[The physical census](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartTaggedCounted.lean) identifies the conversion outlet by integrating the hazard over actual occupation. At each observation time the launched particles split into those still present and those converted strictly earlier. Counting by origin recovers every observed cut and its paid energy prefix. This does not yet couple each conversion with a subsequent thermal trajectory.

## Account for the controller heat store on the complete diluted pulse

[Physical heat storage](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteStoreSample.lean) holds on every controlled pulse. For κ = a² the installed capacity per unit volume divides by κ and the power per volume by κ². The same temperature history is read on the longer clock. [The energy balance](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteStoreInventory.lean) counts emitted radiation and controller storage separately, using the scaled particle and field inventory with either Maxwell offset. This isolated local heat model assumes interception of the extracted power.

## Construct nonzero launches that meet the complete first variation

[Affine boundary motions](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchNonzero.lean) have a unique required scalar divergence correction of class C⁵. Every nonzero translation or dilation has positive normal budget and a localized launch realizing that correction against every test. [General velocities](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchAllModes.lean) have a C¹ profile for C¹⁴ data under the stated positivity conditions, with higher regularity through order five given the corresponding scalar stretch. The first derivative and singleton solution do not establish continuation.

## Control both predicted inverse angles and analytic defects on a common strip

[Simultaneous inversion](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinAnchorPredictorBudget.lean) bounds the two angle changes and residuals on one reduced complex strip. [Predicted frequencies](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinAnchorPredictorDefect.lean) give the required defect assuming the stated scalar bounds, holomorphy at the target zero sections and the real chart identity. Metric covariance and the remaining iteration are separate.

## Identify the smooth density of the first vacuum variation at the outer sheet

[Boundary densities](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchNormalDensity.lean) represent the equilibrium traction and first vacuum reaction against every admissible C² normal test. A C¹⁴ velocity vanishing outside the fixed wall suffices for a C⁵ density. In particular the pressure weight for the unknown strain is C⁵ on the torus even with C¹ ambient fields. The plasma part of the boundary law and interval evolution are separate issues.

## Prove global linear ideal stability at the measured physical launch

[The same pulse](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteIdealLaunch.lean) starts with the actual measured Maxwell field, stress, coil winding and sheet jumps of a positive-beta equilibrium. [Its linear ideal evolution](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteIdealStable.lean) uses physical permeability, pressure, time and mass-weighted velocity. The unique global finite-energy weak solution controls bulk strain, both sheet heights and displacement increments. The estimate permits neutral drift and the height coefficient retains a². This is the fixed-wall ideal problem at release, with free positive inertias. Nonlinear or driven kinetic stability remains open.

## Differentiate actual vacuum response under angular shifts of the test

[Mixed derivatives](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchMixedRate.lean) give smoother angular dependence than is available by differentiating a translated C² test directly. With C¹⁴ velocity vanishing off the wall interior, both the first vacuum variation and equilibrium sheet pressure admit C¹² operator families on unshifted test gradients. The relabeling preserves the prescribed periods. The [controlled lift](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFourierLift.lean) localizes to an arbitrary open collar.

## Track physical alpha density, velocity and electrical work on the controlled pulse

[One sample](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartPhysicalExistence.lean) realizes the whole-vessel bounds, signed current scan and the observed fast-helium law. With κ = a², its active density is f(t/κ,x/κ,p)/κ in physical volume. The same histories satisfy the velocity equation, electrical work on live intervals, and both phase-observation martingales. No Brownian motion in that filtration or thermal descendant coupling is asserted.

## Recover the full launch density and differentiate exterior work in two parameters

[Fourier reconstruction](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFourier.lean) gives a unique periodic density, even C⁵, for every launch functional satisfying the smooth angular orbit condition. It acts on all periodic C² tests. The [exterior response](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchAction.lean) is a C¹³ family in operator norm for joint C¹⁴ charts. Applying the latter to translated tests and constructing compatible nonlinear evolution remain separate steps.

## Measure the force and pressure errors in the diluted physical units

The [whole-vessel witness](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteBalance.lean) bounds the change in each charged stress component over all space and the total weak force on the vessel. Normalize by the physical length cubed. The mean square stress tolerance scales like the square of pressure, and the force tolerance like pressure. Both estimates include the disturbed region at every physical time.

## Observe fast helium on the physical clock of the diluted Maxwell pulse

[Both martingale laws](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartPhysicalRecord.lean) use the same measured fields, physical seconds and angular and conversion rates. The total fast-birth count scales by the square of the duration multiplier. Initial, conversion and active distributions are pushforwards of one observed path measure.

## Estimate the predictor on the complex momentum disk

[The first correction](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinAnchorPredictorFiber.lean) controls the energy and angular residuals in terms of the derivative errors over a disk covering the displacement. The metric realization identifies both momentum derivatives. Verification of the disk and secant estimates on separated tori is still needed.

## Identify the density required by all normal launch modes

A [necessary regularity condition](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchForced.lean) follows from the full first variation. For a prescribed surface velocity the scalar transverse correction is unique when realized by a continuation.

## Control whole-vessel magnetic and electric means on the funded pulse

In the [simultaneous family](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteControl.lean) the magnetic and electric root-mean-square fields obey prescribed positive ceilings at every time. All field changes lie in a single fixed compact set of arbitrarily small relative volume. The launch is bounded pointwise in all space. The same witness carries both protected tori, the paid radiation band, direct thermal observations and signed current scans in physical amperes. These bounds entail large integrated sheet currents at large scale.

## Project both fast-helium martingales to the observed phase trajectory

The [projected law](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartMarginals.lean) has the initial, active, conversion and terminal marginals. The kinetic and conversion martingale tests use only the phase observations through the test time. Almost every observed history lifts to a physical flight.

## Measure the diluted current on physical planes and expose the sheet-current cost

The [signed current scan](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinDiluteScan.lean) now integrates the physical six-species current over planes and compares it with the winding current of the actual diluted coils. The bound holds simultaneously on the prescribed intervals. Reducing the field comes at a price in integrated sheet current.

## Prove the obstruction missed by every prescribed finite family of sheet tests

For each [finite list](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchOmission.lean) there are instantaneous data meeting every selected first-order identity, all scalar inequalities and the exact diagonal equality that cannot start an interval solution. A smooth scalar representation of the full boundary functional would suffice to solve the first-order condition.

## Retain the two measured tori and local equilibrium for the entire diluted pulse

The [protected release](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinDiluteProtected.lean) preserves both current-free transform witnesses, the exact launch magnetic field and a positive-volume core with pressure 512696.52288 divided by the duration multiplier. The proof computes the local force and pressure from the charged particles.

## Realize the dilated launch field with physical windings and both current sheets

The [physical launch](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinDiluteLaunch.lean) includes the rescaled volume coils, both signed sheet periods, pressure jump relations and the original beta. The launch field, the incident field and their difference obey an arbitrary positive pointwise bound throughout space for all sufficiently large dilutions. The pressure tensor at launch is computed from the charged species.

## Characterize the full first derivative of sheet balance by polarization

The [polarized response](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchPolarized.lean) of the minimizing vacuum depends only on the normal traces. Its equality with sheet work for every smooth test is equivalent to the entire first derivative of the exterior weak pressure law for any smooth lift. The equivalence is at launch.

## Verify the fast-helium generator and conversion martingales in one physical filtration

The [common filtration](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartShared.lean) sees the joined trajectory and conversion history. The generator and rate integrals are along this one path from birth to the earlier of observation and termination. All restart increments telescope for all pairs of times on a single full-measure set. Terminal survivors contribute no conversion.

## Couple the dilated thermal and Maxwell equations with the paid measurements

The [joint family](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDilutePulses.lean) uses one pair of fields for thermal kinetics and the six-species Maxwell sources at vacuum permittivity. The paid history includes density and temperature computed from the physical distributions, energy centered on enlarged cells, physical outward fluxes, and the Gauss reading with the distributional perimeter. All volume labels keep their original resolution. The field ceiling concerns the protected tube.

## Prove physical Maxwell laws for the longer pulse with all six species

The [physical field equations](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinDiluteMaxwell.lean) hold at vacuum permittivity on the dilated vessel. Both divergence laws hold on every time slice and the two evolution laws hold on every prefix against compactly supported spacetime probes. The charge and current are moments of all six populations at the reduced density.

## Separate every scalar launch inequality from the necessary vacuum response

The exact [diagonal launch condition](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchThreshold.lean) depends only on the sheet values and divergence. At fixed smooth trace with nonzero normal motion one can prescribe any real excess over the vacuum cost. Positive excess passes the inequalities with arbitrary uniform slack and excludes interval evolution with those boundary data. Zero excess attains the equality.

## Realize a funded radiation band and thermal pulse at any protected field ceiling

The [same witnessed run](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteExistence.lean) supplies sharp signed readings in the reference coordinates, the four dilated kinetic equations, and a physical photon launch integral charged to absorbed gain 16. The field ceiling holds throughout the enlarged protected tube. Pulse duration and device dimensions are unbounded and the target density falls as the reciprocal duration. The proof uses the group model in that tube.

## Differentiate the minimizing vacuum and impose launch compatibility against every test

For every connected nondegenerate solution interval, the [initial velocities](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchCompatibility.lean) of the shell and gap obey a coupled work identity against every independent wall-zero test. The magnetic variation includes the projected response of the minimizing vacuum field in the zero-moment Hilbert subspace.

## Derive the thermal kinetic equations across the full dilated pulse

The [four SI equations](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteEquations.lean) hold on the enlarged spatial domain and the full extended clock. Density, force and angular frequency divide by the clock multiplier. Source densities divide by its square. Particle masses, charges, momenta and speeds do not change. The proof tests at every pair of physical times.

## Meet the protected-tube photon budget by increasing duration and lowering density

The [diluted spectral prescription](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinDiluteFamily.lean) covers all sufficiently large dilation factors under the stated band data. In the one-group model the shifted spectrum, physical transfer rates and launch debit obey the required bounds even for a reference field above the old peak ceiling. Density and duration both change. The cost in size and elapsed time can be extreme.

## Retain the generator identities on completed helium histories

The [kinetic history](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartKnownPhase.lean) observes the initial phase, past physical phases and earlier conversion. It supports both the conditional rate identity and the centered sum of all stopped kinetic-generator increments. A single martingale for the global physical trajectory requires telescoping these terms.

## Constrain simultaneous rotation, dilation and translation of the outer sheet at launch

For initial velocities induced by a similarity, the [normal strain condition](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchSpinRigid.lean) forces the dilational part and the normal motion to vanish with the matching divergence or pressure rate. A tangential infinitesimal rotation can remain in a symmetric geometry.

## Preserve finite-pulse performance under simultaneous dilation and dilution

The [performance theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDilutePerformance.lean) multiplies length and duration by k ≥ 1, divides the density floor and actual densities by k, and preserves all temperatures and the output goal. Power and fuel ceilings scale by k, inventories and cumulative heat by k². The argument proves the transport identities, wall inequalities and gain test under this transformation. Reconstructing the physical equations is a separate step.

## Meet the scalar launch inequalities for all auxiliary lifts at once

The [all-lift construction](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchAll.lean) retunes the normal derivative at fixed boundary trace. With the stated positivity and regularity, instantaneous solutions meet all scalar response inequalities simultaneously by a prescribed margin. The vacuum variational bound uses only one comparison velocity for each normal speed. Actual interval evolution remains open.

## Identify active fast helium and account for work along the joined trajectory

The [completed fast law](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartWork.lean) recovers every active phase distribution including the terminal snapshot and the spacetime occupation measure. The joined flight remains continuous in position and momentum through restarts and has the kinetic energy increment given by electric work on every active subinterval.

## Cancel the first variation of the finite-pressure return predictor

The [cohomological correction](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinAnchorCohomSlope.lean) yields quadratic residuals at a retained frequency. An adjoint equation with a tested residual and two mean values suffices to certify the predictor slope and centering. This still requires quantitative estimates on the physical family.

## Prove simultaneous signed current bounds on intervals with sharp endpoints

On any constructed device, [one unperturbed measured ten-second run](../../PlasmaLean/Design/CircularMovingGraphRelSpatialRelaxAll.lean) controls the [plain mean of the signed SI readings](../../PlasmaLean/Design/CircularMovingGraphRelSpatialRelaxScan.lean) over all intervals in a central range at least as wide as the chosen positive relative minimum. The target fraction of linked winding current is arbitrary if all six angular strengths can be chosen sufficiently large. There is no smooth detector assumption. This does not imply a bound on the mean absolute value or on an individual section.

## Prescribe the normal derivative at fixed initial sheet velocity

The [normal derivative construction](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchPrescribe.lean) changes the first pressure response without changing the surface velocity or the instantaneous equations. Under the positive coefficient and budget hypotheses the change can be prescribed simultaneously on every auxiliary lift. Any finite list of scalar necessary inequalities admits arbitrarily large slack. Extension in time is a separate problem.

## Prove the conversion martingale along a single fast-helium flight

The [compensated conversion count](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartMartingale.lean) is a martingale on the observed history. Its compensator is one integral of the conversion rate along the stitched phase during the active flight. The end of the pulse censors surviving particles, and the conversion and survival measures are recovered separately.

## Prove the conditional conversion intensity on completed fast-helium histories

On [completed histories](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartPhysical.lean) the measured conversion indicator has the compensator given by the actual segment exposures. Identifying the interpolated physical filtration is separate. The [inner return bounds](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinAnchorBand.lean) show why an alternative proof of the first jump will also be needed in the moderate amplitude window.

## Identify a scale-independent metric condition on the cancelling torus

The [necessary inequality](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinAnchorWall.lean) for the original comparison criterion is unchanged by uniform spatial dilation with field renormalization. A 5300 T ceiling on the cancelling surface would require an extremely large poloidal derivative relative to cylindrical radius. A peak bound in the core alone does not give that ceiling.

## Bound the release volume near any regular meridional cut

The [uniform edge estimate](../../PlasmaLean/Design/CircularMovingGraphRelSpatialRelaxThin.lean) for both physical sheets controls the release collar crossing any sufficiently narrow slab around any central meridional plane. The fraction of the area scale can be made arbitrarily small before taking large length. The proof uses transversality, null level sets and the Jacobian of the normal tube.

## Identify the necessary normal strain on the outer surface at launch

For a nonzero initial translational or dilational velocity trace, [the strain inequality](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchStrain.lean) requires the normal derivative relative to the affine rate to have a positive product with the normal speed somewhere on the sheet, under the stated sign and solution assumptions.

## Construct arbitrarily small launch data with no interval of ideal evolution

The [counterexamples](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchSmall.lean) have smooth velocities supported close to the outer pressure surface, match the equations on the launch singleton and have arbitrarily small positive kinetic energy and small first derivatives. No solution on a nontrivial connected interval through launch can agree with the prescribed initial velocity even in a thin one-sided collar. This excludes unrestricted extension of such data, while allowing compatible launches.

## Join the restart excursions with the observed birth and final distributions

The [renewal argument](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartChain.lean) yields finite nonempty histories linked in spacetime and momentum with the prescribed entry and exit laws. Each excursion is counted with [the entire preceding history](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartReadingLaw.lean). Retaining the compensator on these histories requires a further conditioning argument.

## Rule out normal translations and dilations at launch under matched pressure rate

The [initial obstruction](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchRigid.lean) applies to an affine normal launch with arbitrary tangential slip and a matching pressure derivative. A nonzero affine velocity on even a one-sided outer collar is impossible. The proof needs no assumption about later shapes or accelerations. An unmatched normal derivative is subject to a quantitative work inequality.

## Recover the physical cancelling return from a predicted graph

The [return theorem](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinAnchorReturn.lean) establishes the physical period cancellation, orientation and exterior field separation from the residual criterion and quantitative chart and orbit bounds. It distinguishes predicted from physical winding. Producing a common chart and verifying the estimates near coincidence are still necessary.

## Test the analytic return by the residual at a coincident surface

The [coincident branch](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinAnchorCenter.lean) has zero return defects on a common regular complex strip. The new [criterion](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinAnchorMatch.lean) prices the actual residual and its secant after prediction. It allows independent predictor offsets and does not require the pressure itself to lie below the former quadratic threshold. Verification of the finite-pressure hypotheses on two distinct physical surfaces remains open.

## Constrain the outer surface motion by the initial shell velocity

The [necessary launch inequality](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchNecessary.lean) uses only the initial shell velocity and any admissible twice differentiable extension of its normal component. Differentiating the actual pressure along the extension gives the comparison with the quadratic cost of the moving surface, without any acceleration or prescribed later shape.

## Measure signed meridional conduction relative to actual winding current on any device

For every device the [ten-second theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpatialRelaxDevice.lean) gives smooth normalized nonnegative half-plane profiles and an arbitrarily small relative [reading](../../PlasmaLean/Design/CircularMovingGraphRelSpatialRelaxRelative.lean) in physical amperes. The outer pressure jump makes the winding normalization nonzero. The rate thresholds depend on the target and profile, and precede all pulse and error requests. This controls signed averages, with no pointwise, unsigned or realistic-rate conclusion.

## Condition neutron and helium flight on the incident trajectories

The [outgoing path law](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointNeutralFlight.lean) starts with zero neutrons, retains both full reactant paths and the reaction mark in the neutron tests, and then retains all three earlier paths for helium. The order is sequential. This does not give neutron tests conditional on future helium motion.

## Verify the fast-alpha excursion clock and the cost of a normal launch velocity

The [single-excursion law](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartReaction.lean) recovers the observed time slices, conversion marks and conditional intensities up to a restart. Concatenation is separate. The [boundary energy bound](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFloor.lean) charges a quadratic cost for the initial normal speed without requiring a later affine shape.

## Expose the separate field cost of the analytic return certificate

[The Newton recurrence](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinKAMDrop.lean) forces 1.1 × 10³⁶ |t| ≤ 1 for the stated return data. With the outer pressure jump the [protected tube floor](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinKAMDevice.lean) exceeds 3.9 × 10¹⁷ T under the envelope hypotheses, independently of current tuning. [The complementary window](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinKAMWindow.lean) separates this certificate from the conditional moderate amplitude target. It does not exclude alternative return proofs.

## Extend the normal launch velocity to a chart tracking the true surface

[The comparison chart](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFollow.lean) uses an arbitrary admissible C² extension of the initial normal velocity. Its wall support is compact and its first derivatives differ from identity by at most a constant times elapsed time. Its surface and vacuum work follow the actual shape over a short time.

## Prove uniform cancellation for the full signed conduction current

[The signed current theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpatialRelaxSigned.lean) gives any prescribed area-scaled tolerance through ten seconds for bounded smooth fixed-direction probes of bounded slope. The six finite rate thresholds precede all stop and run choices. [Relativistic energy controls both momentum tails](../../PlasmaLean/Design/CircularMovingGraphRelSpatialRelaxTails.lean) and the calibration hypothesis follows from operating trials. This is for an unperturbed launch and is silent on absolute currents, point cuts and physical collision rates.

## Construct the positive auxiliary equation for fast-alpha restarts

The [tilted path law](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartRecord.lean) has density exp(3t) times the fast population with the actual fields and scattering. There is no removal before pulse end. Discounted births split into true production and a nonnegative restart term, a step towards a conditional intensity for conversion.

## Prove uniform angular relaxation for the measured annular current

For each smooth bounded spatial test on the release collar with bounded first derivative, [the annular current](../../PlasmaLean/Design/CircularMovingGraphRelSpatialRelaxAnnular.lean) of one species falls below any prescribed area-scaled tolerance through ten seconds under a sufficiently large rate for that species. The proof uses the actual unsmoothed force, reactions and all-time weak balance at an unperturbed launch. Removing the annular cutoff and pricing the required scattering are separate steps.

## Transport the inverse-frequency prescription with a spatially varying stock

A [measured ten-second heat and ray estimate](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinInverseRun.lean) for the pitch law includes the variable seed and the full startup cost. The [family theorem](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinInverseFamily.lean) assumes a 5300 T field cap on the specified tube. This is a chosen one-group classical spectral model. Existence of a reference with that cap is open.

## Derive the shape obstruction from observed shell images alone

[The observed rigidity theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterObservedObstruction.lean) only tests when the actual shell torus agrees as a set with a positive dilation and translation of its reference. It recovers time regularity and gives a prior signed pressure discrepancy for any nonzero excursion under the hypotheses. The general shape problem remains open.

## Recover surface motions from measured moments and track helium energy along paths

[The shape reconstruction](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterRecover.lean) recovers the translation and dilation at an observed outer shape and controls their regularity. Independently, [the causal helium trajectories](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointTimelinePhysical.lean) have continuous position, speed at most light speed, and kinetic increment equal to electric work plus the conversion jump on each launched subinterval.

## Exclude affine shape excursions with matched physical pressure

For [translations and dilations of the outer surface as a set](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterShapeRigidity.lean), the pressure condition prevents a nonzero excursion from identity under the stated regularity and sign assumptions. This argument allows arbitrary tangential relabeling on both sides.

## Compute the inverse-frequency response under axial Doppler shifts

For the pitch law, [averaging the inverse-frequency brightness](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinInverseReading.lean) gives an explicit scalar return coefficient and an initial matching temperature strictly between 15 and 16 keV. The size and slope estimates describe a candidate incident profile. Transport and the postulated field cap remain separate requirements.

## Reduce angular relaxation to finitely many weighted velocity moments

The [radial identity](../../PlasmaLean/Design/CircularMovingGraphRelSpatialRelaxAngular.lean) is exact for the singular inverse-cube generator. A [finite sequence of maximum estimates](../../PlasmaLean/Design/CircularMovingGraphRelSpatialRelaxIteration.lean) gives any prescribed tolerance if the forcing of each fixed moment has a uniform bound and launch moments vanish. The spatial localization and reaction ceiling are independent of the stop. Application to the measured current still requires the kinetic balance and tail bounds.

## Verify a finite spectral envelope for the pitch-weighted dipole law

The [angular example](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinDipole.lean) has an envelope of mass 24.4 at unit field and admits the uniform estimate for any independent observer cosine distribution, including the explicit dipole distribution. This specializes the opacity obstruction to a concrete law.

## Recover outer vacuum work without material label constraints

The [pressure formula](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterVacuumPower.lean) gives the rate of minimum vacuum energy along a regular evolution independently of how the shell labels move. The Piola divergence and flux identities transfer normal work through any admissible chart of the same region.

## Switch from fast to thermal helium in one observation filtration

The [joint timeline](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointTimelineRecord.lean) realizes the observed populations, the stopped fast equation and the thermal equation in one filtration. It includes the actual momentum jump, centered physical noise and conditional reset moments. The mark identities do not assert a compensator for the time of conversion.

## Bound angular opacity uniformly in the brightness profile

A [radial integration by parts and Doppler change of variables](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinUniformPrice.lean) give a cubic lower bound on the required stock for spectra with a fixed finite envelope and smooth overlap. [The resulting exclusion](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinUniformFamily.lean) allows a new brightness at each point. It remains conditional on the spectral envelope and is confined to the high-field family.

## Bound energy in both release layers uniformly in all six scattering coefficients

[The area bound](../../PlasmaLean/Design/CircularMovingGraphRelSpatialCollarTrials.lean) holds through the closed ten-second endpoint. Use one zero-diffusion family and [subtract the balances](../../PlasmaLean/Design/CircularMovingGraphRelSpatialCollarSubtract.lean) on any set covering the two fronts. The reference fixes the constant before all scattering coefficients, momentum stops, sensors and permitted launch perturbations. This controls total local energy, including the time-dependent Maxwell field without the static winding contribution, and does not yet bound the signed conduction current.

## Exclude time-varying translations and dilations with matched boundary Jacobian

Under the pressure and sign hypotheses, [affine surface motion](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterAffineRigidity.lean) from identity is rigid if the Jacobian matches that of the label map, even allowing normal-column shear. The [necessary sign test](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterNecessary.lean) and a quantitative prior power bound constrain departures from this case. General surface motions remain open.

## Give the fast and thermal helium stages one history-dependent law

The [joint causal law](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointLaunchRecord.lean) retains the incident and neutron histories in the fast-stage Gaussian increment and stopped generator identities. The same law has the conditional thermal equation after conversion with the observed populations at all times.

## Determine the work of the outer sheet from the normal derivative

The [weak surface identity](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterBoundary.lean) holds for general shell maps. For affine surface labels, [the rate of change of the comparison energy](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterTransfer.lean) is exactly twice the integrated normal power of the load mismatch, retaining the full material Jacobian on the sheet. This does not require an affine fluid collar.

## Localize the launch spectrum and price nonconstant incident profiles

The [sector comparison](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinSectorContrast.lean) exhibits a nonempty local detector with a ten-second incident band even when a single global fundamental band is too costly under the stated core-strength window. The [nonconstant spectral calculation](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinCubic.lean) gives a necessary cubic stock bound relative to efficiency for dilated measures. Neither supplies a field in that window or an unconditional photon closure.

## Remove field tuning from the global ten-second comparison

The [arbitrary device theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionScaleComparisonAnyDevice.lean) starts with any reference device in the construction. The same moving ideal solution and an actual measured operating record satisfy global magnetic and material stress mean square bounds with constants selected before length. This includes zero angular coefficients. It uses the marked plan and the ten-second operating theorem directly and does not claim the extra tuned sharp current tests or an attainable field ceiling.

## Control simultaneous translations and dilations of the outer surface

The [coercivity bound](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterCoercive.lean) controls the squared displacement of the center and squared change of scale together for small changes. The vacuum periods depend only on the moving boundary sets for chart histories with the same start. This bound leaves the pressure work of a general normal stretch to be determined.

## Test the selected field against the photon energy and broaden the launch budget

The [energy comparison](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinRecoil.lean) shows that the fundamental band assigned by the classical vacuum prescription requires photons above the kinetic energy support on the selected high-field family with relative tolerance at most one. This defeats single-particle emission in that prescription without extra work. The separate [conditional window](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinRange.lean) tests a larger light allowance and gives sufficient and exclusion ranges. Neither is an assertion of a device at a moderate field.

## Quantify the extreme field cost of tuning via the geometric current bound

The [field estimate](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinFloor.lean) puts the product of the requested relative current tolerance and the magnetic floor above 2.5 × 10¹⁵ tesla in the indicated gyromotion family selected by the sufficient threshold. This exceeds the classical regime for small tolerances. The bound applies to this selection argument alone. The [conditional launch calculation](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinLedger.lean) also checks a larger radiation allocation against the initial stock.

## Prove the thermal helium stochastic law with the previous reaction history revealed

The [conditional thermal evolution](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointCausal.lean) retains the driving Gaussian increments, the quadratic variation, the square-integral representation and the momentum equation after the preceding reaction histories and conversion mark have been revealed. This conclusion concerns the post-conversion path.

## Compare measured and ideal pulses in mean square across both interfaces and the vacuum

The [common scale theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionScaleComparisonScaled.lean) fixes a nonzero signed launch speed and all deviation constants before the length. For every sufficiently large physical length L and every marked run at the indicated tolerances, the [magnetic and material stress estimates](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionScaleComparisonMarked.lean) bound the squared error integrated over the whole physical vessel and divided by L³ by a constant divided by L. The fixed gap field solves the vacuum equations. A moving pressure sheet can change the state by a finite amount on a set of volume O(L²), while the surrounding open observation region retains the strict pressure discrepancy. Exact kinetic coupling remains open.

## Identify the vacuum and all outer traces under radial rigidity

The [trace equations](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterTrace.lean) force unchanged density, magnetic field and deformation gradient at the outer torus under radial rigidity. Velocity, its spatial derivative and acceleration vanish there on a nontrivial interval. A fixed outer torus as a set is enough to fix the physical vacuum field almost everywhere throughout the gap.

## Continue the charged fusion daughter through conversion to thermal helium

The [helium completion](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointHeliumRecord.lean) matches each in-pulse fast helium loss to a thermal trajectory at that time and position, with the independent redrawn momentum prescribed by the measured model. It retains the four-body reaction law and all surviving paths. The kinetic energy drop at conversion lies strictly between 900 and 7000 keV. The model treats the energy and momentum given to the medium through its own transfer rules.

## Derive rigidity of a radial outer interface from the plasma motion alone

The [stronger obstruction](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterRigidity.lean) assumes only radial shell motion in a possibly varying one-sided outer collar, a connected interval through launch, and the stated positive pressure jump and permeability. The vacuum labels, gap map size and other motion are unrestricted beyond the solution conditions. A continuous path on a fixed domain preserves the vacuum periods, supplying the missing first variation without a prescribed gap parametrization.

## Prove that the measured finite band rate differs from a fixed opacity prescription

The [opacity separation](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinDistinct.lean) holds on a nonempty open time set within each positive initial interval for each fixed band and fixed coefficient in the earlier model. The measured response of the electrons makes the equality a quadratic identity in a quantity that varies immediately at launch.

## Test the vacuum fundamental band against the measured heat and light budgets

The [device theorem](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinDevice.lean) fixes the band from the measured field range and the 55 keV electron support. Assigning all radiation to that band at flat Rayleigh–Jeans brightness yields a sufficient test for a peak of at most 140 T. Existence at that bound remains open. For sufficiently large field tuning, including the selected subfamily, the initial photon stock required by this model exceeds the stated budget. This excludes that closure within the budget and leaves frequency dependence, harmonics, dispersion and feedback to be addressed.

## Exclude a nontrivial common radial history at the plasma vacuum interface

The [outer sheet theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterStationary.lean) applies to solutions with p > q ≥ 0, positive permeability and a connected time interval containing launch. It requires a dilation on a shell collar and corresponding gap labels on the outer torus, with a small smooth gap map. The reduced energy derivative imposed by momentum is incompatible with a strict quadratic lower bound over any interval of scales. Motions away from the collar and their accelerations remain unrestricted by the radial hypothesis. General nonradial motion is open.

## Preserve stopped conditional kinetic laws for the charged daughter after splitting

The [conditional four-track theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointConditionalRecord.lean) retains the stopped test, momentum and driver martingale identities on the launched fast helium segments and their marginal in the common reaction measure. The observed information includes the phase and driver histories, segment start and censored end. It excludes conditioning on the complete future of the four histories.

## Identify the finite-band exchange rate and exhibit spectral ambiguity

The [device theorem](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinFamily.lean) applies the measured electron law to a prescribed band with flat Rayleigh–Jeans brightness. Under this added Einstein model the two-polarization mode count fixes the rate and gives a quantitative sufficient smallness test for the ten-second transfer estimates. Equal total light energy admits both signs of exchange when the spectral distribution varies. The choice of band, the emission spectrum and the validity of the closure for the actual device remain external.

## Compare both ten-second evolutions at identical physical points and exclude pressure equality

The [common-scale existence theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionScaleComparisonDevice.lean) supplies real radial motion at each sufficiently large measured scale, with a fixed range of reference velocities. On an open region containing both marked tori, the [magnetic discrepancy](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionScaleComparisonMeasured.lean) is bounded by a constant times elapsed time over length. The [pressure error](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionScaleComparisonDefect.lean) also has a strictly positive lower bound of that order at positive times for each nonzero rate. This precludes exact stress equality under those hypotheses.

## Compute the flat-brightness cyclotron response from the measured electron law

With the additional classical angle-averaged Einstein relation, [the response and brightness threshold](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinRecord.lean) are explicit electron moments on the protected tube. For flat incident brightness on the spectrum, the threshold lies between 10.37 and 21.1 keV. Converting this coefficient into a grey opacity requires a spectral band and the associated mode density.

## Derive the four-thirds exponent as a necessary moving-contact condition

The [jump calculation](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyJumpGamma.lean) tests weak momentum in shrinking neighborhoods of the inner pressure surface. A nontrivial common dilation and translation on the adjacent collars at one instant force the exponent four thirds whenever the pressure jump and permeability are nonzero. The argument allows independent maps elsewhere and arbitrary finite smooth accelerations. For the prepared shell motion the condition is also sufficient.

## Join four measured trajectories at every fusion event almost surely

The [four-track theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointTrackRecord.lean) joins two incoming paths and both outgoing histories on one collision law with a positive calibrated count. It records contact in spacetime, the marked momenta and four-momentum conservation. Both daughters have positive lifetime and the neutron survives to the terminal time. The alpha history measure accounts for all gross births and conversions. Brownian statements apply to the population laws before conditioning on reaction endpoints.

## Prove that the radial motion is normal on an extremal ray and transverse on a patch

The [normal speed theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyTransverse.lean) chooses the extremal parameter and a fixed open patch using the device alone. The normal velocity realizes the Hausdorff speed at that parameter. Its distance from every tangent vector stays above half this speed throughout the patch for every nonzero positive-duration pulse.

## Verify future Gaussian increments on all launched reaction path segments

The [conditional increment theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRevealed.lean) retains the Brownian law after each split. A past observation may use the parent history up to the test time, the segment start and its end censored at that time. New future cuts preserve these observations for a segment that has already started.

## Extend expansion and contraction to any prescribed duration at fixed mass densities

The [dilated radial family](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionScaleRadialDuration.lean) admits a spatial scale for every duration. At that scale, all sufficiently small physical rates of either sign preserve both marked tori and change the core volume strictly. Kinetic energy, displacement, speed, relative density and both one-sided magnetic differences satisfy absolute tolerances. The price is an uncontrolled vessel size and a rate threshold that may depend on the size.

## Measure the exact change of the inner core and exclude rigid motion

[The shape theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyShape.lean) identifies one extremal label on the pressure surface for all launch rates. The displacement in Hausdorff distance equals the absolute change in dilation times the radius there. Scaling the diameter rules out any ambient isometry between two distinct times. The signed change in volume has an explicit lower bound in magnitude.

## Split occupied paths into positive-duration segments with prescribed extra births

[The partition theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRounds.lean) uses thirty proposal stages under a splitting rate bounded by three per second on the ten-second interval. Each segment follows the original path and every live population marginal is unchanged. The excess entry and exit measures both equal the prescribed weighted occupation.

## Carry the two marked tori through expansion and contraction at small kinetic cost

The [fixed-device theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyPulses.lean) chooses a common lifetime before both tolerances. At every sufficiently small nonzero rate of either sign the volume changes strictly, both marked tori retain their transforms and zero loop currents, and kinetic energy remains between a positive floor and an arbitrarily small ceiling. The estimates include both one-sided first derivatives and relative fourth-order errors on the plasma cells.

## Control the first derivatives on each closed plasma region during expansion

[Closed cell regularity](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorHomologyJetClosure.lean) includes uniform first derivative convergence on the two closures separately. The estimates reach order four on arbitrary compact subsets inside the cells. Higher magnetic derivatives scale by an explicit factor in the affine collar.

## Bound both one-sided magnetic fields as the dilation rate tends to zero

The [material comparison](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyLimitState.lean) applies on the full common interval, to velocity, displacement and relative density on all labels, and to each magnetic trace on the closure of its own plasma cell. The allowed rate is chosen after the desired accuracy.

## Prove short-time expanding and contracting ideal cores at fixed densities

[The existence theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyExistence.lean) realizes all bounded radial launch rates on a common interval for adiabatic exponent four thirds. The pressure interface changes volume strictly at every nonzero rate. Both components of the total pressure scale by inverse fourth power. A weighted pullback of the independent test fields proves the global [momentum equation](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyMomentum.lean), with the exterior held fixed.

## Attach neutron histories to the paired fuel law through the end of the pulse

The [neutron extension](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointNeutralRecord.lean) lifts any paired incident law to include a neutron trajectory, with matching birth phase, strictly positive lifetime and survival to the end of the measured interval. The given reaction measure is preserved.

## Construct the material flow for a homologously moving interface

[A single flow](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyUniform.lean) joins affine expansion or contraction to the stationary exterior on a common interval for bounded rates. The [core volume](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyVolume.lean) is exactly the initial volume times the cube of the dilation factor. The global jump condition requires a separate argument.

## Join the expanding affine profile to the stationary shell by a local MHD solution

The [interior layer theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorHomologyUniform.lean) gives a common solution time for bounded dilation rates. It reproduces the exact affine solution and rest in separate collars, propagates magnetic divergence, and controls the spatial derivatives through order four as the launch rate tends to zero. The interior equations work for every adiabatic exponent greater than one.

## Establish exact material scaling for a linearly expanding inner collar

For a flow equal to a homothety near the inner sheet and the identity outside the transition region, [material density and magnetic flux](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyCore.lean) scale by inverse powers three and two. The [exterior vacuum](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyChart.lean) still solves the full static problem. This is a conditional calculation in preparation for the existence theorem.

## Realize prescribed duration and small total kinetic energy at fixed mass densities

[Fixed-density ideal pulses](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionScaleDuration.lean) are available for any prescribed duration on a suitable spatial dilation. Choose the scale before both tolerances. Every sufficiently small positive vertical speed gives a translating inner sheet, the two embedded current-free tori, a positive kinetic floor, an arbitrarily small absolute energy ceiling and opposite changes in the shell over an initial subinterval. Displacement is controlled in units of the chosen scale. No bound on the required size or coupling to fusion is asserted.

## Realize the measured neutron population in mass-normalized momentum

The [neutron law](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointNeutral.lean) uses the measured neutron density and source after a constant momentum change by the alpha-to-neutron mass ratio. The normalization preserves physical position, time and velocity, with the Jacobian included in the change of density. No vanishing scattering assumption is required.

## Prove the ideal equations on enlarged domains at fixed mass densities

The [spatial dilation theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionScaleSolution.lean) verifies the momentum equation for every test on the enlarged regions, including both moving interfaces, by pulling virtual velocities back with inverse length. Elapsed time scales with length, both mass densities stay fixed, and [kinetic cost](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionScaleEnergy.lean) scales as the cube of length.

## Construct the physical fast helium stochastic law in the measured fields

The [fast helium law](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointAlpha.lean) uses the measured fields and the original fast population, angular scattering and net source. The alpha mass and charge agree with thermal helium, allowing the reuse of the physical acceleration. Linking individual gross birth events to the resulting paths is a further step.

## Track fourth derivatives of the enlarged open cells through a full scaled pulse

The [scaled regularity result](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionScaleJetFamily.lean) controls the material fields on both open cells through order four. Each spatial derivative contributes one inverse power of length, and the speed tolerance can be chosen before length.

## Prove arbitrarily fast local responses at small speed and kinetic cost

The [short-time solution](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDriftFastSolution.lean) has uniformly small amplitudes and kinetic cost on a positive interval. Choosing the launch transition sufficiently thin forces relative density and magnetic secants above any prescribed rate on two open balls. Neither the balls nor the duration are uniform as this rate increases.

## Transport the material fields, charts and wall vacuum under spatial dilation

[Spatial and temporal dilation](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionScaleVacuum.lean) preserves the static vacuum law on the actual enlarged gap. Simultaneously the material acceleration acquires the inverse length factor, the magnetic field and density are transported unchanged and the displacement is still a valid chart.

## Force simultaneous magnetic and density changes in two open shell balls

The [magnetic response](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDriftMagneticSolution.lean) holds for one choice of launch profile and all nonzero velocities in a bounded range. There are two disjoint shell balls on which relative density has opposite signed secant bounds and the magnetic field at a fixed material label separates at a positive linear rate. The initial interval for these inequalities can depend on velocity.

## Identify the shared fusion history count and prove it is positive

The [joint event bound](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointLower.lean) identifies the mass of the paired history measure with the measured cumulative count, including its restrictions to the recorded cuts and time prefixes. At ten seconds the count exceeds a strictly positive calibrated fraction of the nominal inventory.

## Establish fourth spatial regularity in the two moving open plasma regions

The [open-region theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorDriftJetTheorem.lean) identifies genuine fourth spatial derivatives of the Eulerian solution on each of the two open moving cells. The result uses differentiated Cauchy limits and exact agreement near each edge. The interface retains distinct field traces.

## Keep both mass densities and the entire interval fixed as the energy ceiling falls

The [common interval theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDriftUniformPulse.lean) fixes the device, both densities, a positive lifetime and a family of actual translating pulses before the tolerances. Every sufficiently small positive vertical speed maintains both marked tori and stays below the chosen kinetic ceiling with positive kinetic floor. The fields converge through order four at paired points. Two disjoint shell balls exhibit opposite density changes on an initial subinterval.

## Prove opposite density changes in the shell and control the fields at corresponding particles

The [two-ball theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDriftTwoBalls.lean) proves a strict quantitative rise and fall of density on two disjoint shell balls for every nonzero drift during an initial subinterval. In the [uniform device family](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorDriftJetDevice.lean), field derivatives through order four converge at corresponding material labels. The comparison follows the interface instead of comparing fields across a jump.

## Choose a common moving-interface lifetime for all bounded core speeds

The [moving family](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDriftUniformSolution.lean) shares one positive time interval at the original masses over a fixed ball of core velocities. Displacements, speeds, relative density and material magnetic fields converge uniformly to equilibrium as the speed decreases. The Eulerian transition profile converges through order four away from the moving contact.

## Give all bounded translation speeds a common shell lifetime

The [uniform layer theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorDriftUniform.lean) chooses the lifespan and the matching bands before the core velocity in a fixed ball. The Eulerian shell data vary continuously through four spatial derivatives with the launch velocity. The chart and the material time interval are separate issues.

## Carry both marked current-free tori on a moving-interface pulse of arbitrarily small cost

The [travelling family](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDriftDevice.lean) exists for every reference device at its original positive densities for a nonzero time. A common positive floor and an arbitrary ceiling bound the kinetic energy throughout. The inner sheet moves at constant speed and both embedded current-free tori translate with it. The outer sheet stays fixed. For any prescribed duration both reference densities can be rescaled by the same factor while retaining the entire path.

## Carry both marked tori and their zero-current tests with the translating core

The [vertical translation](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDriftAmpere.lean) carries the two marked embedded tori and all their Ampère integrals in the actual transported field. The core density remains constant. The [energy formula](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDriftEnergy.lean) factors the launch kinetic cost into a fixed inertia times speed squared.

## Prove local ideal evolution with a genuinely moving inner pressure interface

The [translating-contact theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDriftSolution.lean) solves the ideal evolution equations with arbitrary constant core drift on a positive time interval. The initial velocities smoothly taper off inside the shell. The outer pressure sheet and the vacuum remain stationary. For two distinct times the Hausdorff distance of the inner interfaces equals the elapsed time multiplied by the speed. This construction requires positive shell pressure and uses the original positive densities.

## Construct the Galilean transition between a translating core and a stationary exterior

The [localized shell theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorDriftMHD.lean) realizes the transition as a smooth compact launch for the localized hyperbolic system. Local comparison with the equilibrium on one side and the exact translating solution on the other gives two collars of agreement. The divergence constraint is transported inside the band using the already matched edge fields.

## Prove common spacetime contact and four-momentum balance for the fuel histories

The [event law](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointContact.lean) places both reactants at the same spacetime point and at their assigned incident momenta. The matched pair of product marks conserves total energy and three-momentum almost surely. Integrating the local reaction density gives the event count on measurable spacetime sets.

## Reduce translating-contact solutions to a local shell layer

The [shell gluing theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDriftJoin.lean) realizes the free-interface weak equations from a local solution in a band strictly inside the shell. The core has constant translation velocity. The outer sheet, wall and gap are stationary. The chart follows the globally extended velocity, and all traces and virtual work match exactly.

## Attach both full fuel histories to the same physical fusion event

The [common event theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRecord.lean) matches both complete D and T histories at their preterminal stopping times to one physical spacetime reaction draw, including the incoming momenta. The outgoing marginals are the fast alpha gross birth measure and the neutron source. Brownian properties apply to the unrestricted species laws. Conditioning on a reaction can bias the noise.

## Transport density and magnetic flux through a moving shell patch

The [transition flow](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDriftExtend.lean) extends a velocity field from an interior shell band by a constant velocity on the high side and zero on the low side. Exact local matching permits the two extensions. On paths remaining inside the wider band, the material density and magnetic field agree with the Eulerian ones and supply the required momentum identity.

## Prove momentum matching across a translating inner pressure surface

The [moving contact theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDriftWork.lean) glues the core, shell and static outer gap when the motion is a translation at the inner contact and stationary at the outer edge. Only a spatial momentum identity inside the transition layer is required. In material coordinates the work change vanishes off that layer. The remaining difference localizes to a compact spatial test. The two tangential traces remain independent.

## Glue two stopped stochastic histories to a common event law

The [history coupling](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointParticipants.lean) attaches full fuel histories including their Wiener coordinates to a common event measure with the required endpoint marginals. Terminal survivors are excluded from the event class. Identification of the physical event projections is a separate step.

## Control the ideal motion uniformly in time and space at the original densities

The [fixed-density stability theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorFamilyDevice.lean) gives a common time interval for smooth launches in an interior ball with bounded eighth-order norm. Within that class, sufficiently small initial kinetic energy controls the density, velocity and magnetic field through four spatial derivatives uniformly in space and time. Both pressure interfaces stay fixed.

## Preserve the two marked current-free tori during an active compressive pulse

The [active ideal pulse](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorActiveAxis.lean) moves a ball of particles strictly inside the innermost marked magnetic surface. Both embedded irrational tori, the rotation bounds and all their zero-current tests persist at every time. The kinetic energy stays between a positive floor and the chosen ceiling. The time is positive at the launch density. A prescribed duration can be reached by changing that density.

## Give a common interval for compact interior MHD launches at fixed densities

The [common branch](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorFamilyContinuous.lean) allows any smooth velocity supported in a designated interior ball with a fixed eighth-order bound. One positive lifetime works across the class. The unperturbed magnetic field contributes a fixed term to the energy. The comparison speed and localization use common bounds.

## Prove joint continuous dependence on smooth energy sublevels

The [uniform local theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteCauchyFamilyTheorem.lean) gives one common lifespan and joint continuity of spatial derivatives through order four with respect to launch data, time and position. It uses the pointwise topology within a fixed eighth-order energy sublevel. The sublevel bound supplies the compactness that pointwise convergence alone would lack.

## Support ideal motion and the measured reacting experiment on one reference wall

The [device theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorDevice.lean) applies the interior existence proof to every reference device. It supplies both the quantified kinetic witnesses and the compressive ideal solutions on one selected winding with its corrected pressure surfaces. They are distinct evolutions. The [coil family](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorCoil.lean) admits the same ideal launches for arbitrary strictly ordered positive pressures.

## Prove uniqueness and choose a common lifetime for bounded smooth launch data

The [family bounds](../../PlasmaLean/Design/CircularMovingGraphWallFiniteCauchyFamilyBounds.lean) give one time interval and common bounds for every smooth compact datum in a fixed energy sublevel. Spatial derivatives through order four are uniformly Lipschitz in space and time. The data may have different supports. [Uniqueness](../../PlasmaLean/Design/CircularMovingGraphWallFiniteCauchyFamilyUnique.lean) follows from comparison on the support of the spatial coefficient in both directions of time.

## Construct genuinely compressive ideal motion at any interior point

The [interior existence theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorExistence.lean) constructs a compactly supported launch with arbitrarily small positive kinetic cost, moving a chosen core particle and changing its density. The original densities give a positive interval and rescaling the core density permits any prescribed duration. The interfaces are fixed. This proof uses the checked Cauchy theorem and has no local solvability hypothesis.

## Prove local classical existence for spatially localized symmetric hyperbolic systems

The [local existence theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteCauchyExistence.lean) proves that smooth compact data for a smooth localized spatial coefficient with a uniformly positive diagonal symmetrizer admit a classical solution on a nonzero two-sided interval in three dimensions. The signed one-step identity controls the variation of the metric and the quadratic remainder. Paired transport bounds the first variation. This closes the uniform iteration and compactness argument without invoking any external PDE theorem.

## Recover a moving compressive core from one localized Cauchy problem

The [local launch theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorMHDLaunch.lean) reduces an actual compressive pulse in the core to one smooth seven-component initial value problem. The equilibrium data are analytic in the interior, and divergence propagates locally by the induction equation. A compact magnetic extension need only be solenoidal on the physical region. The construction assumes positive pressure in the core.

## Reduce existence on each smooth energy sublevel to a bounded energy increment

The [sublevel argument](../../PlasmaLean/Design/CircularMovingGraphWallFiniteCauchyUniform.lean) collects bounds over the finite family of coordinate words and components. Uniform boundedness of the signed energy difference quotients for controlled families suffices to obtain the entire iteration and its classical limit.

## Cancel the leading centered transport terms at every derivative order

The [paired transport estimate](../../PlasmaLean/Design/CircularMovingGraphWallFiniteCauchyVariation.lean) controls the sum of the first variations with the metric held fixed. The two potentially singular terms for opposite matrix entries combine by symmetry, a translation and a first difference of the shared coefficient. Leibniz errors are uniformly square-integrable. The differentiated right side multiplied by the mesh size also has a uniform square bound.

## Control all component derivatives by a positive eighth-order energy

The [energy estimate](../../PlasmaLean/Design/CircularMovingGraphWallFiniteCauchyEnergy.lean) uses all spatial derivative words through order eight. Positivity of the diagonal metric and a bound for their total energy give square-integral control through order eight and uniform pointwise control through order five.

## Iterate the smooth symmetric scheme for a common time interval

The [integer iteration](../../PlasmaLean/Design/CircularMovingGraphWallFiniteCauchyIterate.lean) advances in both directions from a smooth profile with compact support. A single bound on the spatial derivatives, the rates and the energy increment throughout a sublevel suffices for a classical solution on a common time window.

## Localize the compressible ideal MHD system and prove exact collar agreement

The [collar theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorMHDCollar.lean) gives a time window of exact agreement with the static state outside an interior ball for a solution of the localized symmetric equations. The new matrix has a positive diagonal symmetrizer. The component identities recover the mass, induction and momentum laws where the coefficients are physical. This step takes a classical solution as input.

## Prove a weak Brownian realization of each measured kinetic species

The [weak stochastic equation](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingLevyRecord.lean) realizes the measured species histories on an extended finite law. Every vector increment of the continuous driver is a Gaussian triple independent of the entire enlarged past. The angular stochastic integral recovers momentum, including the zero scattering case. This establishes weak existence separately for each of the four species. Uniqueness and joint reaction coupling remain open.

## Bound nonlinear coefficient derivatives and the variation of the symmetrizer

The [composition proof](../../PlasmaLean/Design/CircularMovingGraphWallFiniteCauchyChain.lean) controls the derivatives of localized nonlinear coefficients through order eight. It also bounds each metric coefficient, its spatial derivatives and the rate of change under a bounded perturbation of the state.

## Control smooth profiles and centered differences uniformly in the mesh

The [spatial estimates](../../PlasmaLean/Design/CircularMovingGraphWallFiniteCauchyEmbedding.lean) control five spatial derivatives of compactly supported data by the square integrals through order eight. The mixed partial estimate uses three integrations on Cartesian rays. Centered differences cost one derivative uniformly in the step size. The product estimates separate the highest derivative without a multiplicity loss.

## Prove finite propagation and equilibrium collars for smooth symmetric systems

The [domain of dependence theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorConeCollar.lean) uses local energy and flux on shrinking cones. Agreement with a reference solution on the initial annulus gives a shorter interval of exact equality on an inner collar. This isolates the interior construction from any auxiliary field outside the matching ball.

## Pass from bounded centered approximations to classical local solutions

The [limit theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteCauchyLimit.lean) extracts a classical local solution from two-sided centered approximations on a common time window. It proves convergence of spatial derivatives, the PDE and joint twice continuous differentiability. A uniform time window and estimates for the approximations remain to be proved.

## Supply complementary Wiener noise and recover the physical momentum

The [extended history law](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingProductRecord.lean) preserves the original measured marginal. Three independent Wiener coordinates supply the missing variance. The resulting driver is a continuous martingale with identity conditional covariance rate throughout the pulse and recovers momentum by angular stochastic integration. Independent Gaussian increments of this driver are a separate assertion.

## Set up centered differences for the ideal interior Cauchy problem

The [two-sided grid](../../PlasmaLean/Design/CircularMovingGraphWallFiniteCauchyData.lean) formulates a local Cauchy problem with a diagonal symmetrizer and no imposed spatial boundary. A centered difference acts on smooth functions of continuous position. It commutes with all spatial derivative words. Uniform short-time bounds and passage to the limit are still required.

## Keep the shell fixed while extending a supplied compressive core motion

The [family theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDilationEulerian.lean) needs one interior Eulerian realization of the specified smooth data. Its conclusions hold for every target duration and every positive resting shell density. They include uniform upper and strictly positive lower kinetic bounds and two-time estimates on the moving core. The moving core density depends on duration.

## Keep the compressive motion separated throughout the rescaled time interval

The [sustained motion theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDilationSustained.lean) starts from a supplied ideal solution having nonzero velocity and divergence at an interior point. On a fixed ball it separates position and transported density for every pair of times and keeps kinetic energy above a positive floor for the entire prescribed interval. Both reference densities can change with the duration.

## Recover momentum noise from normalized tangential integration

The [reverse representation](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingReconstructAngular.lean) recovers each momentum noise component by integrating the original angular coefficients against the normalized tangential martingales. Bounded continuous approximations give convergence in mean square and uniformly in outer probability even with the low momentum singularity. This uses the original finite law throughout.

## Dilate the time of ideal solutions at invariant kinetic energy

The [time change](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDilationInterior.lean) sends any given positive-duration interior motion to any target duration by scaling the core reference density by the squared duration ratio. It preserves the kinetic energy at corresponding times and can leave the resting shell untouched. It gives no continuation at fixed masses.

## Construct tangential martingales by inverting angular diffusion on active phases

The [tangential representation](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingLiftRecord.lean) uses a continuous partial inverse on the original history law. The normalized martingale has the tangential projector as covariance on active phases and zero covariance elsewhere. The proof also gives the cross covariance with momentum. The independent complementary noise and Brownian representation remain separate steps.

## Realize the material pulse from an interior Eulerian MHD solution

The [Eulerian reduction](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorEulerian.lean) constructs the material maps and transports the magnetic field and density from the initial data. A classical interior solution whose velocity vanishes on a collar suffices to obtain the global ideal solution with genuinely changing density. Local Cauchy existence and the collar estimate are separate inputs.

## Use the magnetic trace to lower the no-exit radius from order seven to four

The [new stability theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteReducedWeighted.lean) requires a single tail of the fourth Fourier moment to stay small at a possible crossing. Any diverging extra weight suffices, including a logarithm. The new multiplier and frequency split allow the cubic error to be paid by the magnetic trace. There is an explicit fifth-moment threshold proportional to the eleventh power of the radius over the ninth power of the moment cap. Order seven is still required to be finite at crossings for synthesis, with no uniform bound. Continued smoothness of the solution remains a hypothesis.

## Glue interior ideal motions and construct compressive launch data

The [interior launch theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorLaunch.lean) constructs a compactly supported compressive velocity with arbitrarily small energy in the actual core. Any interior realization glues to the fixed shell and wall vacuum and gives nonzero displacement and density change at small positive times. The gluing argument and the initial data are unconditional. Solving the local interior Cauchy problem is a separate step.

## Bound finite pulse deviations and gain uniformly over angular laws

The [common estimates](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakUncutFamily.lean) hold for every traced complete run. At fixed profile and solver threshold the phase, cell, field and gain constants can be chosen before the angular law, the sensors and the sampling radii. The survey bounds still depend on the rate. This is an a priori estimate. Constructing runs at a single solver threshold for all rates remains open.

## Represent kinetic test martingales by momentum integrals

The [integral theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingItoRecord.lean) identifies the centered corrected kinetic tests with stochastic integrals against the three momentum martingales on the original finite measured histories. Left endpoint sums converge uniformly in mean square and in outer probability. A common almost surely uniformly convergent subsequence works for each countable family. This does not identify a Brownian driver or represent arbitrary martingales.

## Recover the measured estimates for every history satisfying both sensor and raw laws

The [uncut observations](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakSensorDevice.lean) transfer the physical bounds to any metered run satisfying both defining kinetic equations, even for nonradial sensors. A large auxiliary window can be restored without changing any surviving history. Existence holds for the covering physical apertures. The universal estimate alone gives no existence guarantee for an arbitrary sensor.

## Replace the order-thirteen crossing bound by a single Fourier tail test

The [spectral criterion](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionSpectrumTail.lean) requires only the seventh Fourier moment and control of its tail outside a chosen finite set at the crossing. For a given smooth ideal motion a low kinetic launch forces any crossing to put almost the entire prescribed radius outside that set. Any nonnegative weight tending to infinity times the seventh moment suffices for a uniform threshold. This includes a logarithmic weight and any added positive fractional power. Propagation of an appropriate tail bound remains open.

## Choose the actual metered phase aperture before the winding and all rates

The [full measured family](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakApertureDevice.lean) uses one physical radial sensor fixed before the winding and the unbounded nonnegative coefficients. A common reindexing retains the launch, electromagnetic fields, phase histories and all ten seconds of the selected runs. The solver cutoff, sampling and dilation choices remain downstream of a bound on the coefficients.

## Verify the corrected equilibrium in the full weak ideal equations

The [stationary solution](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionRest.lean) has the original corrected vacuum, the three identity maps and the exact reference energy on every time interval, for positive mass densities and every adiabatic exponent greater than one. The momentum law holds for all admissible tests including tangential slip. The proof uses total pressure cancellation and a volume variation at the fixed wall. This establishes nonemptiness at rest and leaves perturbed existence open.

## Identify the momentum martingales and their explicit angular diffusion tensor

The [SI momentum system](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingSdeRecord.lean) decomposes the momentum on each lifetime into the relativistic Lorentz impulse, the angular drift and a three-dimensional continuous square-integrable martingale. Its compensated products give the explicit tangential covariance and an angular square root, including zero rate or zero momentum. This is a martingale formulation. No Brownian representation is assumed.

## Derive an ideal no-exit theorem from the initial velocity without a particle travel bound

For a [smooth solution](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionNoExit.lean) starting from the undeformed regions, the initial kinetic energy pays for change of shape and density. Continuity of the relative histories replaces any restriction on the distance traveled by material particles. For sufficiently small initial kinetic energy the Fourier order-seven radius cannot reach its prescribed threshold while the crossing chart is small and the order-thirteen bound holds there. The velocity test, energy budget and transported periods are derived. Smooth existence and continuation under these bounds remain open.

## Prove exact continuous-time conditional covariance for the particle martingales

For each of the four observed populations the [kinetic process](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingCovRecord.lean) now has square-integrable compensated tests. Each product minus its integrated angular covariance is a continuous martingale. The covariance of two compensated increments is identified on every earlier event for arbitrary ordered real times, including the endpoint of the pulse. This concerns the same birth and removal law with arbitrary nonnegative scattering.

## Derive interface velocity matching and independence of vacuum flux from the lift

The [trace theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionTrace.lean) derives normal velocity matching from the two moving cell images. It uses local inverse differentiation and allows tangential slip. The [relative homotopy](../../PlasmaLean/Design/CircularMovingGraphWallFiniteRelativeFlux.lean) proves that any two small supported charts with identical boundary parametrization give identical physical vacuum flux constraints. The prescribed normal flux on the outer wall need not vanish.

## Separate the physical detector aperture from the angular regularization cutoff

The [aperture replacement](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakApertureMeter.lean) preserves the time-indexed readings, global dynamics and energy of the same metered solution for any sensor covering the physical support and the fixed collision threshold. The replacement also works on a tail of the extracted regularizations with the same launch and histories. The physical aperture can precede all nonnegative scattering coefficients. The auxiliary solver cutoff and dilation threshold are still allowed to depend on the parameter range.

## Derive three-region energy conservation from weak momentum and the vacuum equations

The [conservation theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionConservation.lean) applies to a given smooth motion of the two material regions and the vacuum chart. The three normal velocities match pairwise at the interfaces and tangential slip is allowed. Testing weak Eulerian momentum balance on the actual velocities and using the variational Maxwell law gives zero derivative of the sum of both kinetic energies, both plasma potentials and the physical vacuum minimum. All work integrals are finite. The separate existence of the instantaneous vacuum solution is proved. Existence and smooth continuation of the full motion remain open.

## Derive the Lorentz equation without scattering and radial work along all particle paths

In the [observed process](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingPathControlRecord.lean), momentum magnitude is almost surely absolutely continuous on each lifetime for all nonnegative scattering. Its signed radial derivative includes the zero-momentum case. With zero scattering the full vector momentum is absolutely continuous with the relativistic Lorentz force as its almost-everywhere derivative. The bounds use the force ceiling or a supplied bound on the electric field.

## Use common observers across the full calibrated family

The [common family](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakCommonFamily.lean) chooses spatial observers before the upper bound on scattering. It then fixes radial cutoffs before the reaction parameter, the pair of zone histories and all coefficients in the box. The actual nominal launch is shared in both particle and field spaces across those histories and observer choices. The time scale and source assumptions are unchanged.

## Choose one measured device and kinetic bounds before all calibrated zones and scattering rates

The [uniform construction](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakZoneDevice.lean) fixes a single winding, kinetic ceiling, launch and acceleration bounds, work bound and physical momentum support before the calibration in the full stated interval and before all nonnegative scattering coefficients. Bounds on fuel depletion and product and reset sources supply a common kinetic estimate. Detector radii and cutoffs for the selected pair of zones cover bounded boxes of rates. The result concerns the calibrated finite model and allows arbitrary dilation.

## Identify the moving material energy rate with Cauchy and Piola stress work

The [physical stress formulas](../../PlasmaLean/Design/CircularMovingGraphWallFiniteMaterialWork.lean) identify both expressions for the mechanical power at any positive-Jacobian slice of a jointly twice continuously differentiable motion. The determinant rate, mixed derivatives, and Piola transformation are proved. The magnetic stress and virtual work are integrable for square-integrable magnetic fields and smooth tests, which includes the instantaneous vacuum projection. This is a kinematic identity.

## Differentiate the constrained minimum on the moving vacuum domain

The [vacuum derivative](../../PlasmaLean/Design/CircularMovingGraphWallFiniteGapMinimum.lean) holds on any set of chart times of a jointly twice continuously differentiable motion. The energy is the infimum over square-integrable fields on the moved region with all the prescribed closed moments. A weak harmonic representative attains it. Freezing this representative in material coordinates costs at most a quadratic error in the time increment. This yields the first variation without assuming any temporal regularity of the minimizing field. Evolution of the interfaces remains a separate problem.

## Differentiate the moving plasma energy and kinetic energy in material coordinates

For a smooth deformation and a continuous reference magnetic field, the [energy derivative](../../PlasmaLean/Design/CircularMovingGraphWallFiniteMaterial.lean) is twice the integral of the magnetic, adiabatic and inertial virtual work in the stated magnetic units. The determinant need only be positive on the closure of the reference cell at the observation time.

## Prescribe common detector radii and kinetic cutoffs for bounded ranges of scattering

With zones and permittivity fixed, the [common observers](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakBoxDevice.lean) have a device and a spatial radius independent of any upper bound on the angular coefficients. Each finite upper bound admits sufficiently large momentum cutoffs and radial sensor choices before specifying the six rates. Dilation and tolerance can still follow the individual rates.

## Choose the winding and momentum support before all nonnegative scattering rates

The [uniform theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakUniformDevice.lean) fixes the zones, work, momentum radius and measured device before arbitrary nonnegative angular rates. Truncation of the integrable angular factor moves its rate dependence into the error threshold. The cutoff, sensor radius, launch tolerance and dilation may still follow the rates. This includes all positive widths at vanishing rates.

## Control the moved magnetic field and admit direct material maps

The [magnetic estimate](../../PlasmaLean/Design/CircularMovingGraphWallFinitePhysicalFields.lean) bounds the squared error of each true moved field from the first-order prediction of its reference side by the same ideal potential excess. The [direct maps theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEndpointActual.lean) applies the shape, vacuum and density estimate to uniformly small smooth maps of the two cells onto their given physical images with no supplied factorization.

## Recover relativistic motion and signed electric work on the measured histories

The [device dynamics](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingPathRecord.lean) supply almost surely exact displacement and signed electric work on every lifetime interval, including the entry and removal observations. The position has instantaneous relativistic velocity and the energy has the measured work rate almost everywhere. No second moment of the force is required.

## Admit uniformly small plasma slips without an isotopy hypothesis

The [extended energy minimum](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEndpointMinimum.lean) and [exit theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEndpoint.lean) permit either an isotopy or a sufficiently small smooth endpoint displacement in each reference cell. A common inward deformation protects the closed-test moments along a homotopy. No smallness of the derivative of the slip is needed.

## Choose the measured winding before the charged scattering rates

The [charged family](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakChargedFamily.lean) selects one arbitrarily strong device independently of the zones and all six scattering coefficients, provided the charged coefficients are positive. The neutron coefficient may vanish. The resulting meter retains continuous point readings, all positive slab widths, a work bound and momentum support.

## Match the kinetic solution at every real time on one continuous path space

The [device process](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingGridProcessRecord.lean) recovers the prescribed active phase distribution at every real pulse time and the full source and removal measures. Continuous causal paths are frozen outside each lifetime and support the simultaneous generator martingales. The [process statement](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingGridProcess.lean) has no auxiliary occupation mark.

## Bound all detector widths even with zero angular scattering

The [nonnegative-rate theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakNonnegative.lean) includes vanishing angular coefficients and every model slab half-width up to one. At fixed times the kinetic trace is identified almost everywhere in the offset, simultaneously for any countable schedule. Positive scattering of the charged species alone recovers the continuous pointwise current, even with zero neutron scattering. The field threshold may depend on the kinetic preparation.

## Bound the three-region physical energy and exclude low-energy interface exit

The [physical minimum](../../PlasmaLean/Design/CircularMovingGraphWallFinitePhysical.lean) controls both graph heights, a half-order surface term, the squared distance of the vacuum field to the moved harmonic representative and both density errors. The [conditional exit test](../../PlasmaLean/Design/CircularMovingGraphWallFiniteBudget.lean) allows nonnegative kinetic energy and a bound on incoming work, with separate hypotheses on the Fourier tails and the material representation.

## Construct continuous causal phase paths and real-time kinetic martingales

The [real-time theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingGridRealMart.lean) extends the single kinetic ledger to almost surely continuous position and momentum on the closed pulse interval. All lifetime and causal constraints hold simultaneously. Each compensated SI tensor test is a continuous-time martingale with its generator integrated along these paths. Identification of all the prescribed intermediate phase marginals is a separate step.

## Control physical density error by exact ideal thermal energy

The [density estimate](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEulerTotal.lean) bounds the squared sum of the two physical L¹ errors by the internal energy remainder times twice the wall volume, divided by the smaller magnetic pressure for positive pressures. It rests on an exponent-independent Hellinger inequality. At zero remainder the full material Jacobians equal one up to each cell boundary.

## Identify the exact Hodge minimum on every moved vacuum gap

For each smooth chart the [weak harmonic field](../../PlasmaLean/Design/CircularMovingGraphWallFiniteHarmonic.lean) uniquely minimizes physical energy up to almost-everywhere equality. Closed-test constraints in the moved region are equivalent to the full reference flux class. The divergence and curl vanish in the interior in the weak sense. The exact gradient pairing transports any prescribed wall flux.

## Express ideal plasma energy in the two actual moving volumes

The [material energy formula](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEuler.lean) composes independent particle rearrangements with the common interface displacement. In each moved plasma region it identifies the exact magnetic and adiabatic energy integral and conserves the mass. The vacuum contribution here is still written in the reference chart.

## Prevent interface exit below a positive energy threshold with bounded Fourier tails

The [no-exit theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteNoExit.lean) fixes the graph charts before the time history. A continuous order-seven radius cannot reach the prescribed small value if the order-thirteen norms there are bounded in advance and an admissible state there has less than the threshold energy. These are conditions on an evolution. No existence or propagation of smoothness is assumed in the local minimum theorem.

## Fix the momentum support before choosing the measured stellarator

The [preassigned support theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakMatched.lean) fixes the two zones and, for positive diffusion rates, the work and momentum bounds before the survey tolerances, winding amplitude and device choice. The [common family](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakFixed.lean) uses one jump bound and admits arbitrarily large magnetic amplitudes. Dilation thresholds can still depend on the device.

## Identify conditional occupation along one causal particle history

The [generator identity](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingGridPath.lean) holds on every rational time interval for every bounded Borel past weight. Given the history, the occupation measure is Lebesgue time on its actual lifetime pushed forward along its own Borel phase values. This removes the auxiliary phase mark for these measurements. Endpoint data are still rational-time coordinates.

## Keep a common jump bound while selecting the measured winding

The [uniform family](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakUnified.lean) now supports all positive-width measurements and the unified survey result. The [kinetic preparation](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakPreset.lean) can be fixed from the two zones before the final winding. The rate bounds and the actual pulse selection remain distinct statements.

## Realize the fixed-wall energy minimum on the supported ten-second device

The [same reference winding and launch](../../PlasmaLean/Design/CircularMovingGraphWallFiniteDevice.lean) carry the finite-displacement ideal energy minimum and the supported pulse existence theorem. The [reference trial](../../PlasmaLean/Design/CircularMovingGraphWallFiniteAdmissible.lean) attains zero excess, and independent material rearrangements preserving the two cells give admissible trial data. No ideal nonlinear time evolution is assumed for the kinetic release.

## Prove a nonlinear potential energy minimum for two moving plasma interfaces

The [finite deformation theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteCoercive.lean) gives one order-seven Fourier neighborhood of the fixed-wall reference configuration for all adiabatic exponents greater than one. The exact energy controls squared heights, the magnetic variation and the convex thermal remainder. The [flux and mass constraints](../../PlasmaLean/Design/CircularMovingGraphWallFiniteTrial.lean) include independent [material motions](../../PlasmaLean/Design/CircularMovingGraphWallFiniteAdvection.lean) within each plasma region. This variational result leaves global regularity of the ideal dynamics open.

## Control the finite magnetic energy remainder and lift both interfaces

On each [fixed region](../../PlasmaLean/Design/CircularMovingGraphWallFiniteIntegral.lean) a supporting plane for magnetic energy gives a lower bound with a cubic error in the size of the graph lift and no pointwise smallness requirement on the transported flux or mass. The [joint lift](../../PlasmaLean/Design/CircularMovingGraphWallFiniteLift.lean) controls that cubic error by the order-seven Fourier size times the sum of squared reference heights. These are ingredients for a finite perturbation estimate at a fixed conducting wall.

## Bound momentum throughout a realized ten-second pulse before the cutoff is chosen

The [supported witnesses](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakExistence.lean) retain all ten-second measurements with one work and momentum bound through both endpoints, fixed before the error requests and lower cutoffs. The bound may depend on the selected device. Separately, the [ordered peak estimate](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakOrder.lean) chooses a bound before winding strength for every qualifying meter on the uniform-jump family.

## Realize all rational observation times by one kinetic history law

The [rational-time law](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingGridDevice.lean) has the prescribed phase marginals and simultaneous causal and lifetime constraints. An auxiliary measure on histories and marked phase points has the correct occupation marginal and enforces the generator equation on every rational interval with bounded continuous weights on the past. Identifying this measure with evaluation along the history is a separate step.

## Choose the pressure jump bound before the magnetic amplitude

The [selected physical family](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakFamily.lean) has one half-jump bound and one set of shape constants before the magnetic amplitude is chosen. This discharges the geometric input in the winding-independent electric work bound while retaining the full wall and coil conditions.

## Separate the pressure jump from wave geometry in the electric work bound

The [work estimate](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakUniversal.lean) now requires a common jump estimate only. [Uniqueness on the positive branch](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakUnique.lean) and [a bound under the matched period and metric hypotheses](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakPressure.lean) apply to the outer winding trace. Carrying those hypotheses through the family selection remains a separate step.

## Require a genuine pointwise current on the unified ten-second pulse

The [pointwise readings](../../PlasmaLean/Design/CircularMovingGraphRelUnifiedPoint.lean) now appear in both the [unified report](../../PlasmaLean/Design/CircularMovingGraphRelUnifiedReport.lean) and the [actual witnesses](../../PlasmaLean/Design/CircularMovingGraphRelUnifiedWitnesses.lean). On every central cut the continuous positive-time kinetic trace is the negative charge derivative through the final time with the one-sided convention there. Its absolute throughput and interval identities include the full pulse. This statement makes no regularity assumption at launch.

## Differentiate the sharp charge balance at every interior pulse time

For a [continuous section with a sharp reading](../../PlasmaLean/Design/CircularMovingGraphRelMeridianSharpHeatTraceDerivative.lean) the shrinking-aperture current is the negative derivative of the sharp charge at every interior time. The derivative from within the pulse and the peak estimate extend to the final time. The argument assumes positive time throughout.

## Bound finite-horizon wave traces by one constant for all embedded tori

The [Kirchhoff bound](../../PlasmaLean/Design/CircularMovingGraphRelAnnuliUniversal.lean) has a single coefficient for all embedded tori and all nonnegative finite horizons. A [coordinate minor](../../PlasmaLean/Design/CircularMovingGraphRelAnnuliProjection.lean) controls the source determinant and inverse speed. On each of four compact injective parameter pieces a sufficiently small band lies in [one local neighborhood](../../PlasmaLean/Design/CircularMovingGraphRelAnnuliPiece.lean). Only the threshold dilation depends on the geometry and the horizon.

## Realize scheduled kinetic observations by one history with a compensated martingale

The [scheduled law](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingGridRecord.lean) realizes all observations for each fixed nondecreasing sequence. It carries conditional occupation, SI causal support and a [compensated martingale](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingGridMartingale.lean) for the natural filtration. The law may depend on the schedule. The [peak bound](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakDevice.lean) now takes geometric wave and jump bounds as input.

## Recover the continuous SI section current at every positive time and every offset

For fixed positive scattering and the specified launch cap and amplitude conditions, [continuous sections](../../PlasmaLean/Design/CircularMovingGraphRelMeridianSharpHeatTraceDevices.lean) hold on all sufficiently large devices. At every positive pulse time and every real offset the shrinking spatial average converges to a jointly continuous current, which agrees with the kinetic coarea density almost everywhere in the offset at each such time.

## Separate winding and work constants in peak control

The [work estimate](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakLaw.lean) chooses the momentum budget before the winding once bounds on the half jump and free electric field are supplied. Its [meter consequence](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakMeters.lean) controls closed-time support, instantaneous currents and every time interval. Uniformity of the two field inputs across windings remains a separate question.

## Recover continuous signed detector limits and control local comparison fields

[Signed smooth detectors](../../PlasmaLean/Design/CircularMovingGraphRelMeridianSharpHeatTraceInterior.lean) converge at zero width to jointly continuous readings on intervals bounded away from launch. Identifying those limits with the actual sharp current still requires cutoff removal. [The stopped-run limits](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakExtract.lean) also now give the local phase and field comparison needed in the work estimate on each strict prefix.

## Identify the occupation time on every Borel set conditionally

[The conditional clock](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingClockExact.lean) is the mean of Lebesgue measure restricted to the interval from input to terminal time. Compact moment determinacy from Tau Ceti permits a single exceptional set of inputs for every Borel time window.

## Realize the field, current, marked operating records and all surveys on one pulse

[Realized witnesses](../../PlasmaLean/Design/CircularMovingGraphRelUnifiedWitnesses.lean) use a single SI system on every layer-supported neutral launch preserving the specified moments. It realizes the equilibrium at launch, both protected invariant tori throughout the pulse, simultaneous current bounds, marked operating records for every draw and all admissible surveys. The scale remains unrestricted above a threshold, angular diffusion is positive, the stability test is linear at launch and the reaction and causal wall assumptions remain in force.

## Disintegrate the measured kinetic balance in the future light cone

[Conditional kernels](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingIndexed.lean) give the endpoint law and the finite occupation measure for almost every input, both supported in its causal future. The conditional mean elapsed time is the occupation mass. Each smooth test satisfies the measured generator identity up to a possibly test-dependent exceptional set. A common process across intervals is a further problem.

## Recover comparison paths from local field and phase limits

[Resolved work](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakResolved.lean) uses local strong convergence with a bounded reference field and a bounded reference momentum support. Fubini and continuity under translation select a nearby path. The free-field bound and identification of the local limits are still hypotheses.

## Combine the instantaneous current and survey tests on the same measured run

[Combined surveys](../../PlasmaLean/Design/CircularMovingGraphRelSimultaneousReport.lean) identify the complete run, simultaneous phase trace and instrument system for the instantaneous current, short-time signals and all admissible surveys. The conclusion covers the original launch and every permitted neutral change in the two layers preserving the specified moments. There is a distinct such launch for each positive allowed amplitude. Survey performance alone holds for the entire relative neutral class.

## Condition the measured kinetic equation on each input state

For [every subinterval](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingRecord.lean), an endpoint coupling and occupation measure realize the actual kinetic balance with phase births and removals, measured Lorentz acceleration and angular diffusion. The balance holds after multiplication by any bounded Borel function of the input state. Consistency across intervals on a common path space remains open.

## Estimate the driven field along nearby subluminal paths

[Translated work](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakIntegrated.lean) is controlled by the work along a nearby curve, a contribution independent of stopping radius and field amplitude, and a smoothed light-cone discrepancy. A bulk smallness hypothesis absorbs the last contribution even close to light speed. We still need to choose the comparison curves and bound the free electric term.

## Prove simultaneous instantaneous current budgets for the ten-second pulse

[The peak theorem](../../PlasmaLean/Design/CircularMovingGraphRelResolutionsDevice.lean) combines the all-width bounds with the prescribed-charge and survey scenarios of the same device. With positive angular scattering it controls every positive half-width up to one, the canonical current on every fixed interior cut throughout the closed pulse, each interval transfer and the kinetic current on almost every cut at any fixed time. The transfer estimate is meaningful independently of any derivative convention.

## Control instantaneous transverse inventory at arbitrarily small widths

[Uniform thinning](../../PlasmaLean/Design/CircularMovingGraphRelMeridianSharpHeatRuns.lean) turns the inventory at a fixed positive width into simultaneous bounds proportional to each smaller width for the measured run. The proof uses a delayed Gaussian test with positive angular scattering. The local coefficient depends only on patch radius and transversality. The onset of this estimate may still depend on the preparation.

## Verify the measured diffusion product rule and time-weighted balance

The [conditional balance](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingSupport.lean) extends to ambient measures with compact support. The actual kinetic generator satisfies the [diffusion product rule](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingProducts.lean), and its [weak equation](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingTime.lean) admits arbitrary smooth factors of time. Input, terminal and occupation measures are defined. Their full conditional realization and consistency across intervals remain open.

## Control instantaneous absolute currents on every prescribed resolution range

The [combined device](../../PlasmaLean/Design/CircularMovingGraphRelPeaksDevice.lean) bounds instantaneous absolute current on all central offset slabs and all pulse times for every compact interval of positive widths up to one in model coordinates. The field amplitude is fixed before specifying the resolution floor. Launch accuracy and dilation may depend on it. The [sharp peak theorem](../../PlasmaLean/Design/CircularMovingGraphRelPeaksReduction.lean) remains conditional on NarrowStock at shrinking widths for positive angular coefficients. Its two readings are the canonical flux derivative on every fixed central cut and the kinetic current for almost every cut at each fixed time.

## Control the backward kinetic probe uniformly in its final width

The [comparison on short time intervals](../../PlasmaLean/Design/CircularMovingGraphRelMeridianSharpHeatDuhamel.lean) uses the measured equation with the actual fields, an acceleration bound and positive angular diffusion for the tested species. The error scales with the square root of the lag uniformly in detector width, offset and spatial translation. The [launch estimate](../../PlasmaLean/Design/CircularMovingGraphRelMeridianSharpHeatLaunch.lean) uses the two initial momentum inventories and their perturbation allowance. A proof for the whole sharp current still requires controlling the delayed packet and removing the momentum gate.

## Bound both section currents under a subluminal electric work budget

For the measured trace the [path work criterion](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakSharp.lean) replaces an algorithmic stopping cutoff by the initial radius plus a charge factor times the work budget. Subject to the corresponding amplitude condition, the kinetic current at every time and almost every offset and the canonical derivative at every central offset and interior time obey the stated linked current fraction. This approach still requires a uniform work estimate for the fields used by the approximants.

## Condition forward diffusion balances on the entire input state

For a compact state space and a test algebra with the nonnegative diffusion product rule, the [slab theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingSlab.lean) lifts an unconditioned forward equation to a joint input and terminal law and a separate occupation law indexed by input. All tests hold against every bounded Borel function of the input, with the three specified marginals. The proof uses polynomial approximations of absolute value preserving convexity and the unit slope bound. A consistent physical path process across intervals still needs construction.

## Construct a conditional coupling under finite maximum comparison

For the abstract [comparison of test families](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingStep.lean), the ordered finite maxima imply a positive joint measure with the prescribed second marginal and the required identities against all bounded Borel multipliers on the input. Preserving the unit fixes the first marginal as well. The approximation uses Tau Ceti. The corresponding maximum comparison and a consistent conditional law for the kinetic pulse remain to be proved.

## Propagate a momentum bound from pathwise electric work

A [moving cutoff](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakMomentum.lean) given by the supremum of integrated electric field magnitude over subluminal paths ending at the spatial point bounds the transported momentum support at every closed pulse time, almost everywhere in phase. Magnetic strength does not enter the bound. The hypothesis is a common electric work budget along all those paths, still to be proved uniformly for the device family.

## Prove instantaneous particle bounds at every fixed positive detector width

Pack disjoint translates of a patch in a fixed enlargement of its ball. Both planar prefix limits have the same translation invariance, so the [limiting inventory on any interior interval](../../PlasmaLean/Design/CircularMovingGraphRelSnapshotsPacked.lean) is bounded by a constant times its length and the patch width. Smooth detector stocks have a uniform Lipschitz bound by the carrier continuity equation. This gives [instantaneous inventory control](../../PlasmaLean/Design/CircularMovingGraphRelSnapshotsUniform.lean) in every transverse patch at all times including both endpoints and all central offsets. The coefficient is independent of the launch scale, magnetic amplitude, width and kinetic cutoff. The onset of the estimate still depends on the chosen positive width.

## Cancel the leading angular term in the backward kinetic Gaussian

For positive angular diffusion and a momentum gate away from degeneracy, the [backward packet calculation](../../PlasmaLean/Design/CircularMovingGraphRelMeridianSharpHeatCancellation.lean) cancels the leading second spatial derivative. The [generator bound](../../PlasmaLean/Design/CircularMovingGraphRelMeridianSharpHeatBound.lean) costs an integrable inverse square root of the remaining time against an envelope of uniformly bounded spatial mass. The calculation still needs to be applied to the measured pulse, with separate estimates for omitted momenta and launch data.

## Control retarded cone integrals uniformly along subluminal paths

The [timelike cone estimate](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakSensor.lean) bounds the integrated retarded scan of a uniformly bounded function with small spacetime integral. The clock obtained by subtracting the distance from the observation time has an inverse Lipschitz bound along a path of speed strictly below one. Discarding a short interval at the cone tip gives a small bound uniform in the normalized spatial mollifier. The estimate alone does not control all field terms.

## Prove the kinetic generator balance in expectation on the path law

The [path identity](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeGeneratorExpected.lean) tests each recorded species with a smooth signed product of position and momentum functions on any ordered pair of pulse times. The expected change in live reward equals the time integral of the measured streaming, Lorentz and angular diffusion contributions, plus the separate signed phase source. Conditioning on a past event remains open.

## Bound the planar momentum support using the field jump alone

In the [planar energy estimate](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakFields.lean), subtract the constant transverse magnetic background, keeping the full Lorentz field in the kinetic equation. Centering between the two traces gives a [momentum cutoff](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakColumn.lean) depending on half their jump, the seed, charge and pulse parameters. Its transfer to the actual three-dimensional pulse requires additional estimates.

## Characterize sharp current peaks by shorter interval transfers

For a [sharp reading with a current law](../../PlasmaLean/Design/CircularMovingGraphRelMeridianSharpPeak.lean), the peak of its canonical current on the open pulse interval is equivalent to bounds for arbitrarily short forward intervals at almost every time and arbitrarily thin symmetric slabs for each such interval, with arbitrarily small slack. [A sufficient criterion](../../PlasmaLean/Design/CircularMovingGraphRelMeridianSharpLocal.lean) uses absolute slab integrals proportional to the interval length. A bound on the entire pulse alone does not verify that criterion.

## Prove the ten-second absolute charge bound at every prescribed central offset

The [two-face estimate](../../PlasmaLean/Design/CircularMovingGraphRelBandsGeometric.lean) integrates along a finite family of curves covering the pressure layers. Every point of a central slab lies in patches for a parameter set of length at least the reciprocal dilation. A dominated limit in that parameter and a diagonal argument give a common launch tolerance and width range before taking the scale large. [The device theorem](../../PlasmaLean/Design/CircularMovingGraphRelBandsDevice.lean) discharges the whole-slab hypothesis and includes all-survey neutral performance on that device. Absolute transfer on each fixed cut over the pulse can be made small relative to linked current, allowing arbitrary bounded modulations. This does not give an instantaneous peak bound or a moving cut estimate.

## Reduce the prescribed absolute charge budget to a whole-slab estimate

[The conditional device theorem](../../PlasmaLean/Design/CircularMovingGraphRelMeridianSharpScenarios.lean) reduces the prescribed absolute section charge budget to a slab bound with geometric coefficient fixed before choosing the winding amplitude. It retains the earlier device properties, fixed-width readings and nonzero opening signals, and adds arbitrary bounded time modulation on each central cut. The global bound is an explicit hypothesis here.

## Recover the measured momentum distribution at every time on one path law

[The measured phase histories](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCadlagHistories.lean) carry a jointly Borel momentum that is right-continuous with left limits and stays inside the physical cap. At every time, including launch and finish, the Borel position and momentum law is exact. Almost every trajectory has the correct one-sided velocities during life. At each prescribed interior time almost every trajectory has a two-sided velocity. This construction does not yet prescribe the conditional scattering or acceleration law.

## Remove the sweeping condition from simultaneous neutral performance

[All admissible surveys](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilitySupAllSurveys.lean) now meet the ten-second transport and performance conclusions for the full relative neutral launch class. A detector estimate uses only the two physical sheet collars and excess vessel volume. Its error bound has no dependence on the area of a diagnostic boundary. One complete run per launch and one instrument system per trace suffice without any sweep or refinement condition. The survey axioms and supplied safe plant assumptions remain.

## Control measured absolute current across shrinking local strips over the full pulse

[The measured patch theorem](../../PlasmaLean/Design/CircularMovingGraphRelMeridionalClosing.lean) holds on either pressure face at any point admitting a transverse tangent with the stated cost. The estimate is uniform over central offsets and all sufficiently small positive widths for every sufficiently large member of the prepared sequence. The proof transfers the kinetic comparison through the observed subsequence, covers the offset interval by finitely many larger patches, then bounds the short final time interval by the phase cap. The resulting upper bound is independent of that cap and the field amplitude.

## Transfer absolute slab estimates to every prescribed sharp trace

[Lower semicontinuity of the time integral of absolute section current](../../PlasmaLean/Design/CircularMovingGraphRelMeridianSharpAbsolute.lean) transfers an upper bound along arbitrarily small slab widths to the canonical current at any prescribed interior offset. It uses time difference quotients and the displacement recovery law. The conversion from model coordinates to the physical current contributes exactly the square of the numerical light speed.

## Construct path velocities with right continuity and left limits

[Regular path velocities](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeRegularPaths.lean) accompany the exact simultaneous phase observations. Almost every path has one-sided derivatives everywhere and a right-continuous velocity with left limits. At every prescribed interior time almost every path is differentiable with continuous velocity there. The proof bounds counts of disjoint oscillation intervals at each velocity resolution and uses lower semicontinuity in Tau Ceti to retain the bounds in the limit. The history-dependent transition law is still open.

## Bound absolute crossing at arbitrarily small widths by a wider charge inventory

[Uniform comparison of strip widths](../../PlasmaLean/Design/CircularMovingGraphRelTangentFluxExpanding.lean) bounds the time integral of absolute kinetic current averaged over a thin patch by twice the elementary charge times the averaged carrier stock in a wider patch, plus a chosen tolerance and an error proportional to the square root of the larger width. The constants are uniform in the two widths, the offset and the centre for expanding smoothed runs. The measured limit and global cover are separate steps.

## Establish neutral performance on every swept survey and every refinement

[The simultaneous survey theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilitySupAllSweeps.lean) retains the original swept regions as well as every admissible refinement. A finite covering of the smallest reference region transfers the interior estimate there up to a null set. One run per admissible neutral launch and one instrument system per trace suffice for all these surveys and every supplied safe plant.

## Preassign all diagnostic regions for the full relative neutral launch class

[The ten-second neutral theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilitySupUniversal.lean) permits all planned surveys to be fixed before choosing a perturbed launch. One complete run per admissible neutral change and one instrument system per measured trace suffice simultaneously for those surveys and all supplied safe plants. Uniform interior comparison controls the smallest regions without prescribing a central density profile. The perturbation still obeys the original local neutrality and small relative error conditions.

## Bound absolute current on each prescribed transverse patch of positive width

[Local transverse passage](../../PlasmaLean/Design/CircularMovingGraphRelColumnarLocal.lean) has an eventual bound proportional to the prescribed width, independent of the field amplitude and the phase cap. The measured absolute charge inventory tends to the planar column on every compact patch near either face. A tangent translates that column across the strip without changing its value. This controls any fixed positive width on a strict time prefix. Uniform control as the width shrinks needs a further kinetic estimate.

## Pass uniform interior phase control to every fixed time of the measured trace

[The interior estimate for measured runs](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilitySupStrong.lean) controls the essential phase discrepancy by a fixed multiple of the launch tolerance on balls with the stated homogeneous benchmark and clearance. It holds throughout the closed pulse, almost everywhere in the ball at each time. The cell L¹ error is bounded by the same estimate times the volume of the momentum slots. The geometric remainder vanishes on taking the limit at fixed interior margin.

## Compare crossing fluxes at two widths by a smooth kinetic test

[The two-width test](../../PlasmaLean/Design/CircularMovingGraphRelTangentFluxAction.lean) uses a regularized velocity sign and a flat cutoff around zero momentum. Differentiation in the transport direction produces the two transverse kernels. Every other contribution vanishes outside the enlarged strip and is bounded there by a multiple of one plus the electric and magnetic field norms. The constant is independent of both strip widths and the regularization of the singular angular rate.

## Control the nonlinear interior phase and electric field uniformly in smoothing

[Uniform interior stability](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilitySupInterior.lean) bounds the electric field and essential phase error together by a fixed multiple of the initial discrepancy plus a geometric remainder on smoothed backward cones. Each halving costs twice the smoothing radius in spatial margin. The coefficient depends on the prescribed caps, horizon and angular law, and is uniform in both approximation meshes and launch radius. The measured trace limit requires further work.

## Recover all Borel phase and velocity slices on one conull set of times

[Simultaneous microscopic paths](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeSimultaneous.lean) identify the measured phase law and actual trajectory velocities at almost every time, simultaneously for all Borel observations. Countably many generating sets suffice before extending each finite measure identity. For each fixed species and weight the exceptional times are common to all tests. The spatial marginal remains exact at every time.

## Control local charge inventories and transverse slices of planar profiles

[The column estimate](../../PlasmaLean/Design/CircularMovingGraphRelTangentColumn.lean) bounds the mass of a nonnegative planar profile in a transverse strip by its width times the mass in a larger ball. A projected secant gives a quantitative transverse tangent at the meridian of either corrected surface. A separate slow weight bounds the actual absolute charge inventory on every translated ball with a constant independent of the phase cap. The transfer to shrinking strips of the measured current is still open.

## Realize the full measured momentum occupation law on spatial trajectories

[The microscopic path theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeMicroscopic.lean) gives one finite path measure for each observed species and smooth nonnegative momentum weight. Spatial starts and stops and active spatial laws are exact. Inverting the velocity at points of differentiability gives a jointly Borel momentum with the exact measured spacetime phase law. The proof retains every coarse secant estimate in a compact limit. It gives no acceleration or scattering transition law along individual trajectories.

## Subtract the neutral radial comparator from the retarded electric field

[The signed retarded identity](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilitySupDriven.lean) replaces the actual phase on each interior cone by its difference from the localized homogeneous radial comparator. The spatial derivative of the mass probe has zero integral, and velocity parity cancels the remaining comparator term. The resulting representation keeps both the normal and tangential contributions and the signed angular source. Uniform control of the driven field requires estimates on these terms.

## Prove a signed short-time current on a positive measure of sharp meridians

[The SI meridian theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarSectorMeridian.lean) identifies the physical mean angular current as the average over sharp half-planes. At short positive times a set of angles of positive measure gives the signed cubic lower bound. That set can depend on the run and time. The compact mean probe retains its displacement identity.

## Propagate uniform launch discrepancies on backward particle cones

[The kinetic comparison](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilitySupKinetic.lean) controls phase discrepancy on each backward cone by the initial error and an electric field envelope. It works for any angular mesh and arbitrary magnetic field against a radial benchmark. Closing the electric field bound remains open.

## Keep velocity estimates at each coarse level while refining path histories

[The nested velocity construction](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeDepth.lean) joins paths from the leaves up. Each coarse level bounds the error of finite-time position differences uniformly over all further refinements, with a term proportional to the observation duration times its own finite endpoint mass. This addresses derivative information in path limits.

## Cancel the normal polarization in the leading uncorrected angular signal

[The angular reference without the gradient correction](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarSectorRaw.lean) retains the full short-time coefficient in the planar limit. On each pressure face the common normal response cancels by the zero-flux identity. Different incident magnetic fields give a higher-order difference in the normal current.

## Control the nonlinear reaction and controller in essential supremum

[The six-species comparison](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilitySupTransfer.lean) estimates the change in the operating reaction and controller by an essential supremum at fixed caps. The estimate includes all outlet densities by pushforward domination. Transport and electromagnetic feedback still require separate estimates.

## Choose one sharp plane with small absolute charge for a finite family of measured runs

[The common plane theorem](../../PlasmaLean/Design/CircularMovingGraphRelSurveyCommon.lean) bounds the full time integral of the absolute current on one plane shared by any finite list of permitted runs. The exceptional offsets satisfy an explicit length estimate. On the chosen plane the bound applies to both the canonical and kinetic currents, even under arbitrary bounded measurable time modulation. The plane may depend on the list.

## Recover measured velocities from spatial secants at any prescribed observation time

[The sampled histories](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossJoinSampled.lean) recover the measured velocity from short spatial chords at each fixed time, including the endpoints. The radii depend on the observation time and refinement. This statement does not pass a derivative to a limit path.

## Bound the sector correction quadratically and cancel constant normal signals

[The absolute time integral of the sector correction](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarSectorQuadratic.lean) has a quadratic bound up to an arbitrarily small error. [The weighted normal](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarSectorZero.lean) integrates to zero on each full pressure face. A cubic coefficient for the raw reading still requires control of the varying part of its normal response.

## Bound instantaneous section readings after any prescribed finite response

[Uniform detector estimates](../../PlasmaLean/Design/CircularMovingGraphRelTemporalDevice.lean) control every absolutely continuous time weight by the initial weight and its variation. In particular, a relaxation detector with rate k starting at zero solves its first-order equation and stays below k times the uniform charge budget in absolute value. The estimate is independent of the kinetic cutoff.

## Change the whole launch while retaining a preassigned neutral survey

[The centered class](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityCentral.lean) admits an arbitrary common fractional density decrease on the central ball and arbitrary admissible neutral perturbations elsewhere. Forward Euler estimates on compact radial packets justify the comparison with the operating system. The same advance survey works for the whole class.

## Couple full paths to measured momenta and isolate the gradient correction on sectors

[The path coupling](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossJoinPaired.lean) has the right marked stocks at every time and the right spacetime law. Its integrated squared velocity error equals the action deficit and tends to zero. [The sector identity](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarSectorRealize.lean) separates the uncorrected signal from polarization. The linear bound alone cannot recover the cubic lower bound.

## Recover a bounded instantaneous current on each prescribed central plane

[The instantaneous section estimate](../../PlasmaLean/Design/CircularMovingGraphRelSectionThreshold.lean) gives a time-Lipschitz trace on every prescribed plane in the central band. Its negative derivative integrates to the canonical signed transfer. For almost every plane it agrees with the kinetic current almost everywhere in time. The bound depends on the kinetic cutoff. A sufficient field threshold is conditional on that ceiling.

## Exhibit preassigned neutral successes outside the earlier guarded class

The [explicit family](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityEscape.lean) uses one fixed-radius nominal launch ball. At each sufficiently large scale the same preassigned refinement works across a positive interval of neutral amplitudes. Each constructed run violates the previous protected-region hypothesis yet meets all measured pulse tests. This verifies a strict enlargement of the admitted launches.

## Localize the signed cubic meridional signal to any fixed angular aperture

The [localized volume probe](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarSectorDevice.lean) has the same signed coefficient in any fixed positive angular aperture. One preparation precedes the choice of direction and aperture. The [support](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarSectorSupport.lean) is exact at every positive scale. The time, dilation and perturbation thresholds may depend on the selected profile. The construction still includes an exact gradient near each face.

## Join finite-resolution histories of the measured channels into complete spatial paths

[Every positive velocity resolution](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossJoinRecord.lean) now admits complete spatial histories on each of the four measured channels. Internal exchange disappears from the endpoints. The law recovers stock and conditional one-time species and momentum observations. At almost every live time the observed velocity is within twice the resolution of the spatial derivative. The construction does not prescribe a stochastic law for the time evolution of momentum.

## Trace signed charge transfer on every prescribed central plane over every subinterval

[Signed continuity](../../PlasmaLean/Design/CircularMovingGraphRelPlaneOffset.lean) makes the change of displacement flux continuous in the offset after choosing its integral representative. Thus the [zero-width limit](../../PlasmaLean/Design/CircularMovingGraphRelPlaneTransfer.lean) of time-integrated current exists on every central meridional half-plane. For one common device, a [uniform bound](../../PlasmaLean/Design/CircularMovingGraphRelPlaneReading.lean) on every subinterval and every measured run coexists with the [nonzero corrected volume signal](../../PlasmaLean/Design/CircularMovingGraphRelPlaneCommon.lean), preassigned and adaptive neutral performance. This bounds signed charge in seconds of linked winding current. Instantaneous sharp current and unsigned throughput require additional estimates.

## Fix every survey cut before launch given one homogeneous central ball

[One preassigned nested survey](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPreassigned.lean) achieves full measured performance under small neutral perturbations matching an admissible radial evolution initially on one ball of radius twelve light-seconds. The special case of retaining the nominal launch there suffices. This radius remains fixed as the device grows. It is large in SI units. The unrestricted neutral class currently uses the measured trace to select its finest cuts.

## Glue matching endpoint measures into finite histories without a duration floor

The [finite-list theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossJoinTheorem.lean) joins standard Borel segments with identical excess start and stop measures. A strictly increasing real time coordinate excludes a stationary remainder, even if durations approach zero. Summed [visit statistics](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossJoinObservable.lean) recover the original segment law and [the join measure](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossJoinInterior.lean) is the prescribed excess. This abstract result still needs a law of segments with the required dynamics and endpoint data.

## Certify all positive inventory fractions by one nested refinement per neutral trace

[One nested family](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityAdaptive.lean) now yields full finite pulse performance for every admissible neutral perturbation with no protected initial region. The prescribed survey is unchanged above the inverse fourth root of physical scale. The finer regular regions are selected once from the measured trajectory and serve all times, species and safe plant choices simultaneously. The construction retains geometry and targets. It gives no advance or causal choice of those fine regions.

## Bound the absolute current at every meridian and fix the forward detector in advance

The [weighted volume](../../PlasmaLean/Design/CircularMovingGraphRelAxialVolume.lean) of the two collars grows only linearly with physical scale at every meridian. A slowly varying fourth-order weight transfers the estimate to all times and measured runs. The [fixed detector](../../PlasmaLean/Design/CircularMovingGraphRelAxialCentered.lean) now sits at zero and retains the Maxwell balance. Every angle also bounds the full vector norm over both halves at once. The [common family](../../PlasmaLean/Design/CircularMovingGraphRelWindowScenarios.lean) includes swept neutral profile estimates. All 299 affected modules passed a strict rebuild. The amplitude requirement depends on reciprocal width, leaving a prescribed sharp section open.

## Split a regular control volume with uniform time error in its heat and particle signals

The [partition estimate](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPartition.lean) uses fourth moments of a finite coloring and time regularity of cell integrals. For each measured trajectory and prescribed fraction, a regular subset approximates that fraction of the volume, all three particle counts and [the centered heat](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilitySignalsSI.lean) throughout the pulse. The subset is chosen using the trajectory. A single split does not supply a nested family or an advance choice of the fine cuts.

## Prove a signed cubic response for a closed weak meridian on every device

For a [closed meridional probe](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarWeakDevice.lean), the small-time primitive divided by time cubed has the specified signed coefficient in the ordered limits. A common launch preparation and release tolerance work for every nonzero winding. The opposite electric displacement satisfies the same absolute lower estimate and the exact time balance. The result retains the exact gradient correction near the interfaces. It is independent of a pointwise section trace.

## Remove the current smoothing and construct a common closed meridional probe

The [volume reading](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarWeakLimit.lean) integrates the original current, with no convolution, against a continuous probe with prescribed traces. [Normal potentials](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarWeakForm.lean) on the two disjoint collars construct one such probe supported inside the vessel. It agrees with the angular form up to an exact correction near the launch body. The correction matters for a time-dependent current. The result gives a weak meridional signal and does not assign a current to one sharp plane.

## Recover the microscopic squared-speed integral by refining velocity windows

For a finite resolution the [variance loss](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossWindowsGap.lean) is positive at occupied points. The [integrated loss](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossWindowsApproximation.lean) is bounded by the squared resolution times the weighted spacetime mass. The [sequence theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossWindowsSequence.lean) identifies the limit for every sequence of positive resolutions tending to zero. This concerns squared speed. Identifying relativistic energy or joining the resulting path segments requires separate arguments.

## Control swept core and edge measurements at a fixed positive neutral perturbation radius

The [two-zone estimate](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityVariationBoth.lean) bounds the integrated error on every admissible region by a small volume term plus a surface-order correction. For [every swept survey](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilitySurveyed.lean), a radius fixed before the scale gives core and edge profiles, power and reserve margins and inventory thresholds for fractions at least the inverse fourth root of physical scale. The same result includes full measured performance when the past of the smallest resolved cut is protected. Arbitrarily small unprotected cuts require a different estimate.

## Integrate pressure columns in exact normal coordinates on the two physical tori

The [angular integral](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarTorusPair.lean) multiplies the launch coefficient by a full turn. [Normal coordinates](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarTubeIntegral.lean) cover the entire fixed-radius collar of each sufficiently enlarged torus. For any continuous probe with the prescribed tangential traces, the [two volume integrals](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarTubePair.lean) of the blurred current, divided by the square of scale, agree with the columns up to a uniformly vanishing error. Removing the blur and exhibiting a single closed test field remain separate steps.

## Preserve the toroidal angle in the uniform square covers of both corrected faces

The [angular cover](../../PlasmaLean/Design/CircularMovingGraphRelPolarCover.lean) retains the squared distance to every meridian through the radial reparametrizations of the two tori. The [device theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionMagneticDevices.lean) carries the two Lipschitz bounds and these identities through the common choice of shape and current. All 254 affected modules passed a strict rebuild. This supplies geometric information for a detector at a prescribed meridian. The estimate for a fixed physical strip still requires a localized integral bound.

## Recover momentum observations with histories of arbitrarily fine velocity resolution

[A common finite velocity cover](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossWindowsResolved.lean) for each measured pulse admits marked histories in every smooth window with positive weights. Each live segment follows its assigned velocity to prescribed precision. Summing recovers the joint position and momentum observations, flux and signed source. Starts and stops have the same explicitly quantified excess from exchange between windows. Matching these endpoints as microscopic trajectories remains a separate problem.

## Pass local pressure currents to fixed normal segments

[The normal segment limit](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarColumnPair.lean) integrates a unit-mass spatial smoothing of the actual density over a fixed segment at each point. A segment radius of at least eleven in light-seconds gives the same quadratic coefficient as the evolving local measurements. Identifying the integral over a face with a meridional measurement remains separate.

## Derive measured core and edge diagnostics from annular error estimates

[The annular reduction](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityMargins.lean) derives the diagnostic margins for SI density and centered temperature, and finite-pulse performance under the protected-launch condition and explicit annular bounds. A spherical sweep admits geometric tube bounds for the cut regions. Uniform control of the kinetic error in the diagnostic annuli remains an input here.

## Control the instantaneous meridional current with a detector of fixed physical width

[The fixed-width result](../../PlasmaLean/Design/CircularMovingGraphRelWindowScenarios.lean) first specifies the smallest half-width in metres and a relative tolerance. After choosing the amplitude, each sufficiently large dilation has a single location shared by all measured runs and times. Mean absolute section current is small there for every allowed width. A local continuity equation and a slowly varying kernel control transport through the detector. The amplitude cost grows with inverse width. The same runs can have a nonzero localized pressure-face signal.

## Recover conditional momentum laws and separate mean paths from microscopic velocities

[A conditional momentum distribution](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossMarksRecord.lean) recovers the measured position, species and momentum observations along the histories at every time. Its mean velocity is the live path drift. Its nonzero spread obstructs reproducing the full velocity law by differentiating paths of minimal action at almost every time with positive stock. This leaves other ensembles and microscopic scattering open.

## Control deposition and heat above an arbitrarily small fixed cut fraction

[Neutral perturbations](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityControlled.lean) preserve the measured rate tests and a positive alpha energy reserve on each positive time prefix. Above any preselected sufficiently small cut fraction the heat and number thresholds hold on the full relative class. Fixing the launch on the causal neighborhood of the innermost chosen cut suffices for signed transport on all positive cuts. The all-cut conclusion without this condition and the annular diagnostics are separate problems.

## Identify the drift of individual paths in every measured channel

[The superposition theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossActionSuperposition.lean) realizes the measured spatial law, sources and vector current with equality of integrated actions. On almost every live path the derivative agrees with the local mean velocity J/ρ at almost every live time, the density is then positive and the corresponding integral identity holds on all live intervals. This is the mean flow of the channel. The full distribution of microscopic velocities requires additional information.

## Detect a nonzero early response with paired pressure face probes

[The actual device theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarDevice.lean) gives canonical large runs and a positive cubic lower bound on the absolute time integral of the paired SI reading relative to each active winding, for each fixed longitude and sufficiently short interval. The preparation tolerance and size can depend on the interval. The integrated tangent disk measurements follow the two light cones. They are distinct from current through an individual meridian or a magnetic circulation.

## Bound squared path increments by the measured kinetic action

[A common ensemble](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossActionRecord.lean) realizes each recorded channel with its complete spatial law and vector current and satisfies the sharp bound on mean squared increments on every time interval. The bound uses the integral of density times squared mean velocity. This is an intermediate step toward identifying the velocity of individual paths.

## Bound winding current at every time by a harmonic angular probe

[One device](../../PlasmaLean/Design/CircularMovingGraphRelToroidalScenarios.lean) supports measured neutral perturbations as well as the original recorded family. For that family a common amplitude makes the volume integral of the absolute pairing with the normalized angular form less than any prescribed positive fraction of the linked winding current at every time. The form has period one per turn and the exact Maxwell displacement law. This does not bound current on an individual sharp cut. The local grey calculation still prescribes absorption.

## Measure strict absorbed gain and SI balances under neutral perturbations

[The neutral family](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityMetered.lean) on a ten-second device has physical fields, common nested surveys, measured opening inventories, signed balance on every cut, and recorded absorbed gain above 16.398 for all traced solutions produced by the construction. The gain bound is independent of local spatial error estimates. Any safe plant can be supplied separately. The local deposition floors needed by the operating contract remain separate.

## Pass angular current probes to metered three-dimensional runs

[The paired probes](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarMeterPair.lean) converge at each angle in time L¹ on every strict initial subinterval along the growing family with the common trace bound and adequate cutoff. The continuous limit retains the launch coefficient and a common quadratic remainder. These local current readings do not assert a net current through a sharp meridian.

## Use measured opening inventories in the operating test

[The new observation](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityRecord.lean) retains each measured opening inventory separately, includes centered thermal energies, and charges the startup using the measured electron count. Given the original spatial error bounds and a relative launch error at most 0.021, [the unchanged gain and transport targets](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityObserved.lean) follow. Verifying the error bounds on the perturbed runs is a further problem.

## Identify the spatial path currents on all Borel spacetime regions

[The same path law](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossCurrentAlive.lean) now matches each channel as a vector measure on spacetime. Integrating path velocities on the active portions inside any Borel region gives the measured flux integrated on that region. This preserves the birth, death and time-slice marginals. Surface crossings, pointwise conditional drift and microscopic momenta require further arguments.

## Recover nonlinear planar currents from three-dimensional local measurements

[At each fixed point of either interface](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarProbeLimit.lean) the longitudinal current of an expanding stopped-run sequence converges in local spacetime L¹ to the prescribed nonlinear column. Integrating on a unit-mass tangent disk inside the normal light cone gives L¹ convergence of the probe in time on intervals shorter than the common stopping bound. This does not yet give an integrated current around a meridian of a measured pulse.

## Separate measured neutral gain from equal initial isotope inventories

[An arbitrarily small D–T imbalance](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityObstruction.lean) preserves pointwise neutrality and can achieve the strict measured gain and any prescribed event-yield accuracy. Every admissible observation has unequal initial isotope fractions. A common geometry count cannot represent both as exact halves, so the original spatial ledger fails already at launch. This excludes that particular conjunction for the full perturbation class.

## Charge every inward photon crossing in a local measured gain bound

[Positive one-sided limits](../../PlasmaLean/Design/CircularMovingGraphRelCrossOneWay.lean) exist for weighted translation strips of a bounded detector with a linear bound on the volume near its boundary. [Both photon fluxes](../../PlasmaLean/Design/CircularMovingGraphRelCrossTraffic.lean) recover the signed export by subtraction and separately decay per volume at least as inverse size for either launch. [An empty launch](../../PlasmaLean/Design/CircularMovingGraphRelCrossScenarios.lean) gives a local ten-second fusion ratio above 819.9/50.1 even when all incident light is charged, including returns. Only reactions inside the control volume enter this numerator. The specified grey law and increased auxiliary peak still apply.

## Match the vector currents of measured particle and heat channels by finite-speed paths

[A path measure for each recorded channel](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossCurrentRecord.lean) represents the exact time slices, births, deaths and measured vector flux on every interval tested against every Lipschitz spatial vector field. [Pricing finite increments](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossCurrentMatch.lean) and refining the time steps fixes circulation as well as the divergence. This is a statement about mean velocities. It neither prescribes individual velocities nor reconstructs microscopic momenta.

## Compare perturbed fusion yield with measured electron counts and heat

[The neutral perturbation family](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityRobust.lean) retains a strict ratio above 16.398 at ten seconds for every trace. Both denominators use the actual launch distribution. The entire initial thermal kinetic energy is positive and below a budget of 50 keV times the measured initial electron count. The numerator uses the activated event integral in the two reference regions. The control-volume targets, power supply and wall limits still use the original family.

## Measure both radiation budgets against all six populations and the same event counter

[Both radiation budgets](../../PlasmaLean/Design/CircularMovingGraphRelStockMeter.lean) on the heated part of each measurement cut now use the kinetic moments of all six distributions, the actual gated cooling and free–free channels, and the observed reaction integral at every time. The event weight is the central mass defect. [The count splits exactly](../../PlasmaLean/Design/CircularMovingGraphRelStockEvents.lean) between the heated part and its complement. This checks the radiation balance on the existing trajectory with a reassigned exhaust and a prescribed transfer law.

## Integrate the planar current across angles under joint measurability

[For a jointly measurable raw current](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarMeridian.lean) from the capped family, the angular integral recovers the signed period in the quadratic early-time limit and a corresponding cubic cumulative limit. The absolute current is bounded below by a strictly positive multiple of time squared at almost every sufficiently early time. The existence proof supplies a uniform phase bound. Joint measurability of a selection and transfer to curved spatial interfaces remain open.

## Retain a strict ten-second yield under bulk neutral perturbations

[Every admitted trace](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityFusing.lean) of the selected solution has normalized cumulative yield within the requested tolerance at every prefix. A single positive relative perturbation radius works for all sufficiently large scales. At ten seconds, 17589 keV per activated event divided by the nominal 50 keV per initial electron inflated by the factor 1 + amplitude gives a ratio strictly above 16.398. This radius allows pointwise neutral bulk perturbations with the original launch field. The denominator here is a reference allowance.

## Account for an empty radiation start with metered auxiliary heating

[An empty initial radiation field](../../PlasmaLean/Design/CircularMovingGraphRelOnsetFamily.lean) uses an explicitly raised peak auxiliary limit. The added power equals gross emission at launch, at least 27.6 keV/s per initial electron on the inner tube, with exponential upper bound 32 M exp(−t/(2χ)) and energy at most 64 M χ. [The meter](../../PlasmaLean/Design/CircularMovingGraphRelOnsetReadout.lean) agrees in joules with the balance of material, stored light, export and exhaust on the heated part of each cut at every time. Absorbed gain on the revised history exceeds 816.98/50.1 for literal events when the added energy cap is at most 0.1 keV. The model prescribes absorption and exhaust, with no new heating device or radiation force in the kinetic equation.

## Bound the cumulative fusion yield error for neutral perturbations

[The stability estimate](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityResolved.lean) now covers the phase distribution at every pulse time for each admissible trace. [Activated reaction counts](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityYield.lean) on each prefix differ from the reference burn by at most elapsed time times the square root of volume times a constant times the integrated squared error, separately in the two pressure regions. The statement compares actual reaction events with their homogeneous targets. A bound on the perturbed preparation energy is still needed for gain.

## Recover a nonzero paired conduction current on every planar cut

[The leading current](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarSelected.lean) at one poloidal coordinate selected on each corrected cut has magnitude bounded below by a positive multiple of time squared. This holds for the two length-weighted light fans, in their continuous trace and almost everywhere for the kinetic sections. [Time integration](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarAveraged.lean) on each fan and division by the cube of the elapsed time give pointwise limits whose meridional integral recovers one twelfth of the core moment times the signed period in absolute value. The planar proof takes the time limit before angular integration. A spatial limit at a curved interface is open.

## Measure boundary hits and identify the fuel, electron and ash lifetimes

[Boundary hits](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossClockMeas.lean) for the simultaneous spatial path laws are measurable. [The endpoint laws](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossClockParticipants.lean) identify fuel removals by integrated reaction count, electron survival to the terminal time, and slow helium births from fast transfers. All channels have [positive lifetimes](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossClockDuration.lean) almost everywhere.

## Recover the planar leading term with reactions and singular scattering

[The normalized velocity test](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarDrive.lean) now includes the chemical source and inverse-cube scattering. Their odd moments are lower order by half-turn covariance and truncation of the singular tail. The pointwise planar leading term remains the coefficient of the Lorentz force. Spatial transport and passage to the curved geometry are separate steps.

## Control the volume error across both nonlinear pressure layers

[The averaged estimate](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityAveraged.lean) includes the interfaces in both entire pressure regions. Squared electromagnetic and species distribution errors divided by Λ³ are bounded by K δ² + M/Λ, uniformly over small neutral launches. The field estimate is at every time while the phase estimate is at almost every time. This extends stability in a volume norm with a finite-size term. Verification of all perturbed operating measurements remains open.

## Realize causal first exits for recorded stocks and birth cohorts

[Each measured stock](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossClockRecord.lean) admits a simultaneous law of spatial paths with finite speed and the prescribed active, birth and removal distributions. [First exits](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossClockProtected.lean) on the marked pair and [on measured balls](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossClockRound.lean) satisfy the fractional bounds for every active slice and measurable birth cohort. These are separate laws for each inventory. The construction does not prescribe the velocity current, momentum trajectories or microscopic scattering.

## Identify the leading nonlinear planar force at a corrected cut

[The planar strong limit](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarLimit.lean) controls the free-streaming discrepancy after division by elapsed time squared. [Paired columns](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarCut.lean) consequently recover the nonzero corrected period by integrating the pointwise limits of the Lorentz contribution. Passage to a three-dimensional current and interchange of this limit with integration remain separate issues.

## Bound net light transport by area on an interior control volume

[A fixed reference cut](../../PlasmaLean/Design/CircularMovingGraphRelStripControl.lean) encloses the full quarter-radius tube and lies strictly inside the half-radius tube. The moving boundary strips cancel the spatially uniform part of the fluence. [Net radiative export per unit volume](../../PlasmaLean/Design/CircularMovingGraphRelStripHistory.lean) is consequently bounded by 208 A χ² t divided by the reference volume times Λ. The same device and photon field witness the preparation identity on this growing volume.

## Bound nonlinear phase and field errors in both pressure regions

[The enlarged neutral perturbation family](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityRegional.lean) has a uniform error estimate on unit balls centered more than thirteen light-seconds from both sheets. Squared local field error is quadratic in the relative amplitude at every pulse time. The matching phase estimate holds at almost every time in each species. The constants are uniform in size for the selected sensors. This comparison leaves the interface layer and the measured performance of general perturbed runs open.

## Couple compact causal inventories with birth and removal measures

[The simultaneous coupling](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossClockChain.lean) uses the Tau Ceti compact Riesz representation theorem. [The channel comparison](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossClockMonotone.lean) supplies its hypotheses for stocks in a closed observation window by adjoining the remaining births and past removals to the active density. The result at this stage matches every one-time measure and imposes causal order. A law of microscopic scattering paths is a separate question.

## Identify stored light and net boundary transport on each measured subvolume

[The radiation history](../../PlasmaLean/Design/CircularMovingGraphRelFluxHistory.lean) accounts for both preparation conventions on every bounded measurable subvolume of the protected inner tube. The directional derivative of time-integrated intensity exists for continuous coefficients. [The outward term](../../PlasmaLean/Design/CircularMovingGraphRelFluxOutward.lean) equals the limit of the signed difference on the two boundary strips divided by the translation time. The result assumes the selected grey opacity and the specified material history.

## Continue relative neutral perturbations throughout the plasma

[Neutral continuation](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityDevice.lean) gives a complete weak pulse for every small pointwise relative perturbation preserving local charge neutrality and the same launch field. It permits changes of pressure and density across the occupied domain. The [order of quantifiers](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityBurn.lean) fixes the radius before the dilation. The measured gain conclusion still uses more restrictive data.

## Control overshoot in the singular planar opening problem

[Paired comparisons](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarExcess.lean) bound the spacetime integral of twice the distance of the realized density from the closed interval between the two incoming densities by a cubic in the elapsed time. This leaves the problem of selecting the correct end of the interval along each ray.

## Prove funded causal grey transfer on the protected magnetic tube

[One high-field device](../../PlasmaLean/Design/CircularMovingGraphRelGreyScenarios.lean) realizes the measured pulse and [two contrasting local radiation tests](../../PlasmaLean/Design/CircularMovingGraphRelGreyFamily.lean). An initially empty bounded ray model fails. For prescribed grey opacity, one sufficiently small mode coefficient gives a prefilled solution on the inner tube for every recorded run. [Charging the entire outer tube](../../PlasmaLean/Design/CircularMovingGraphRelGreyStock.lean) on top of the previous preparation leaves absorbed gain at least 816.98/50.1. The proof determines no physical opacity and covers the inner tube only.

## Count initial radiation on the measured six-species pulse

[Measured startup](../../PlasmaLean/Design/CircularMovingGraphRelSpatialPhotonCostRecord.lean) admits up to 0.1 keV per initial core electron on the protected tube if the old preparation loss is reduced. [Keeping the loss in full](../../PlasmaLean/Design/CircularMovingGraphRelSpatialPhotonCostPerformance.lean) gives a revised absorbed gain of at least 816.98/50.1. [Both conventions](../../PlasmaLean/Design/CircularMovingGraphRelSpatialPhotonCostPrefix.lean) have exact homogeneous prefix identities. These statements account for a specified stock and do not provide its transfer law.

## Prove causal inventory survival and separate cubic planar feedback

[The survival theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossConeRecord.lean) bounds the later measured inventory from below by inventory and signed sources in its backward interior for every time interval. It covers all regular positive labels including the transition layers. [The planar comparison](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarColumn.lean) separates the integrated force error into cubic field feedback and the discrepancy from free streaming. The latter term and the passage to three dimensions remain open.

## Match the signed periods in the frozen response of the corrected launch

[The planar launch theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarLaunch.lean) derives period cancellation from the actual corrected faces with their chart orientations. The auxiliary impulse then has a strictly positive magnitude controlled by the core inverse-energy moment and the inner meridional period. Nonvanishing of the actual released conduction current still requires control of the nonlinear evolution.

## Localize the physical field on full backward light cones in the protected tube

[The cone estimate](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionMagneticEnvelope.lean) gives a bounded continuous extension of the squared magnetic field selected before the runs. Every past light ray from the inner half of the tube stays inside the region of exact agreement for ten seconds once the dilation parameter is at least twenty divided by the reference radius.

## Transfer the necessary launch field estimate into a protected comparison ball

[A comparison family](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionMagneticJoint.lean) chooses the squared-field allowance before the conduction tolerance. The pressure jump transfers the required outer field to a protected ball up to that allowance and the fixed pressure term. Under a field ceiling there, the inner-sheet current in reference units must decrease at least linearly with the allowed ratio. No lower bound on that current is assumed.

## Quantify ball exit exposure and isolate the frozen planar launch response

[The spherical exposure bound](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossRoundExposure.lean) is 30 times the speed of light divided by physical radius in SI units for the ten-second pulse. [A separate free-streaming calculation](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarPeriods.lean) integrates the relativistic response of the six launch distributions against a planar source-free Maxwell solution. Matching the two shell periods leaves a core term. Passing this calculation to the coupled moving solution requires a remainder estimate.

## Prove that initially empty causal radiation cannot cover the immediate heat deficit

[The return-power theorem](../../PlasmaLean/Design/CircularMovingGraphRelPhotonDark.lean) tests the same recorded thermal history on a protected high-field tube. Finite-speed retarded transport from zero initial intensity gives at most linear growth of returned power near launch for an integrably bounded angular and frequency kernel. Even allowing an auxiliary rate of 1 keV per initial electron per second there is no such energy balance. Nonzero initial radiation or a change in thermal history needs separate analysis.

## Detect necessary launch fields and rule out uniform gross control down to zero radius

[The small-label theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTinyLabels.lean) finds actual labels of the spherical plan with unbounded ratios of gross crossings to launch counts as their physical radii shrink. [A separate current test](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionMagneticRequirement.lean) forces a lower bound at one point of the outer launch surface in terms of inner current, geometry and requested current ratio. It uses no sufficient tuning threshold.

## Measure absolute transport on a continuous band of interior cuts

[The extended measurement plan](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossRoundScenarios.lean) includes a continuum of concentric balls in the protected core as well as both marked magnetic tori. On each reference band with a fixed positive minimum radius, the gross particle and energy bounds hold uniformly as the device grows. A separate bound applies to admissible charts with a common surface-area to volume ratio.

## Test transparent cyclotron loss on the recorded SI electron distribution

[The same-device test](../../PlasmaLean/Design/CircularMovingGraphRelGyroScenarios.lean) integrates the pitch-dependent power over the actual local electron momentum measure at the reference permittivity. The same histories obey the gross particle, kinetic heat and exit-exposure estimates. Mean gross power on a fixed reference ball has a lower bound proportional to the inverse squared conduction tolerance for this tuning rule. Fully escaping emission would force added heat on a positive-volume tube for an interval after launch. This conditional obstruction leaves reabsorption and modified trajectories open.

## Bound initial exposure to exits and track the field cost of conduction tuning

[The exit envelope](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossFamily.lean) bounds the initially exposed fraction and later homogeneous cohorts by a boundary layer within ten light seconds of either marked surface. The exit estimate applies to any causal path law with the stated starting counts. [The magnetic family](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionMagneticFamily.lean) also retains the explicit sufficient tuning threshold. For this selection rule alone, the field on an open tube grows at least inversely with the tolerance for relative conduction.

## Control magnetic energy over a fixed reference ball by harmonic averaging

[The magnetic energy estimate](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionMagneticRMS.lean) applies the harmonic mean-value theorem to the vacuum field. The resulting physical root mean square has a lower bound proportional to the reference amplitude on a ball of fixed reference radius. Its integrated squared field grows at least cubically with size and quadratically with that amplitude.

## Show why unrestricted small cuts cannot have uniformly small gross fractions

[The small-cut theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTinyDevice.lean) uses positivity of the microscopic flux for deuterons, tritons and electrons. Around every quiet interior point of every recorded experiment, small regular toroidal copies have gross crossings exceeding any specified multiple of their initial populations. The copies are arbitrary regular cuts. They need not be magnetic surfaces or labels of the observed family.

## Bound cyclotron losses and test the prescribed cooling law on the reacting stocks

[An additional classical benchmark](../../PlasmaLean/Design/CircularMovingGraphRelGyroObstruction.lean) bounds gross isotropic emission between 4.45 and 8.65 keV per initial electron per second per tesla squared. A continuous escape fraction with f B² ≤ 1 fits the same energy books and leaves more than 0.16 keV/s of cooling. For f B² ≥ 3.7 almost everywhere the unchanged trajectory needs extra heating above 0.01 keV/s initially, even if the balance need hold only almost everywhere. These sufficient tests leave an intermediate range. They do not determine the escape law.

## Retain an open tube of high magnetic field on the synchronized device

[The magnetic extension](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionMagnetic.lean) retains a core strength witness from the winding construction. At any positive fixed permittivity the selected device can beat any prescribed field floor throughout a positive-volume open tube on the full interval, while meeting the same relative conduction and population estimates. This permits an independent test of the cooling model.

## Control gross kinetic crossings on both marked tori without sign cancellation

[The angular flux theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossScenarios.lean) uses the unique homogeneous momentum measure on an open neighbourhood of each marked torus to integrate absolute microscopic normal speeds. The full-pulse gross particle fractions and laboratory heat per initial electron scale as fixed coefficients divided by physical dilation. They bound each time subset and can be made arbitrarily small on the same runs as the signed all-cut estimates.

## Synchronize relative conduction with the measured pulse on one device

[The common setting theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionScenarios.lean) selects one winding for any fixed positive permittivity and desired section current ratio. For each finite menu it gives common scales for signed all-cut transport, six-species population comparisons and absolute conduction averages with one measured history per profile. The band mean has a Lipschitz bound. On one selected cut the absolutely continuous representative has increments bounded by ten times the allowed current. This is not a pointwise current bound on every section.

## Make measured meridional particle currents small relative to linked ampere-turns

[The fixed-permittivity construction](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionFraction.lean) controls the launch inner sheet period and measured particle currents relative to the nonzero net linked ampere-turns of the actual winding. Given any positive ratio and fixed positive permittivity, the family can make the band mean of the absolute section current at each time and the whole-pulse mean on a selected section smaller than that ratio. Uniform reference face covers and cylindrical clearance control the geometric numerator. The exterior magnetic period grows with the selectable reference amplitude, hence the denominator dominates. The proof allows arbitrarily large magnetic fields and does not give a uniform lower bound on beta, an absolute field limit, small current on every prescribed section or a comparison with a particular individual turn.

## Prove arbitrarily small signed thermal transport on every observed cut and time interval

[The all-cut theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpatialNetScenarios.lean) adds two independent tolerances to the common finite list of settings and all its measured collar perturbations. The absolute value of the signed interval export of each of D, T and electrons is arbitrarily small relative to its actual initial population on each positive cut. The signed laboratory energy export is arbitrarily small in joules per initial electron. Both hold simultaneously over all time subintervals and refer to the same observer histories. Multiply a trace test by a smooth cutoff equal to one near the thirteen-light-second collars. The flux pairing stays fixed and the weak balance now costs only the volume of a slightly larger collar. Small cuts have zero flux and every larger cut encloses a fixed macroscopic inventory. This gives inverse-length bounds with constants independent of the cut and the time pair. Inward and outward crossings may cancel. Gross first exits are separate.

## Detect a uniform pressure departure at the whole boundary at almost every time

[The almost-every-time theorem](../../PlasmaLean/Design/CircularMovingGraphRelStressObstructionAe.lean) chooses a single positive scalar pressure error threshold per run. Outside one Lebesgue-null set of times, every ball about every outer boundary point sees an error above this same threshold on a set of positive volume inside the vessel and pressure collars. For fixed time and radius the volume lower bound is uniform in the center. In the tangent half-space limit a persistent pressure floor forces positive flux against a shrinking detector, whereas its interval integral tends to zero. The fundamental theorem of calculus removes the exceptional times. Compactness over normal directions keeps one threshold, and a countable base gives one null set for all neighborhoods. This proof applies equally to the measured collar perturbations.

## Bound the six-species distribution gap by an explicit fraction of total inventory

[The population theorem](../../PlasmaLean/Design/CircularMovingGraphRelPopulationUniform.lean) compares any two metered pulses on the same dilated pair of homogeneous zones. At each time the space integral of the full momentum L¹ distance, summed over all six species including neutrons, is at most four times the physical volume of the thirteen-light-second collars in reference-density units. Both pulses contain exactly D³(0.2 V_inner + 1.8 V_outer) particles in those units. At large physical scale D their relative L¹ difference is therefore at most K/D for a single geometric K. The scattering rates, sensors, permitted perturbations and even momentum cutoffs may differ or vary with D. This follows by conserving total particle number, subtracting the unchanged complement and comparing the two collar inventories. It gives no uniqueness or continuity in the perturbation amplitude at fixed D.

## Extend current, boundary and phase comparisons to all measured collar runs

[The perturbed diagnostics](../../PlasmaLean/Design/CircularMovingGraphRelPerturbDiagnostics.lean) fix a band of exterior current probes before choosing reaction or scattering parameters. Their clearance is compatible with the robust operation theorem. The exact marked fluxes, section currents, and local pressure and magnetic obstructions now apply to all the measured collar records. The phase comparison also allows two different launch amplitudes and scattering laws. For identical homogeneous inventories the volume-normalized integral of the squared momentum L¹ distance at every time is bounded by a constant divided by physical scale. Here the constant can depend on the kinetic cutoffs. A strict rebuild checked all 84 affected modules.

## Localize unavoidable pressure changes simultaneously along the whole edge

[The active boundary theorem](../../PlasmaLean/Design/CircularMovingGraphRelStressObstructionEdge.lean) localizes the scalar pressure obstruction to every neighborhood of every outer boundary point. Exponential probes centered at a point of nearest contact with an exterior ball give local thresholds. A countable spatial base and the Baire theorem give a common dense Gδ of times. At each such time in the pulse and each fixed spatial resolution, compactness gives uniform positive amplitude and volume thresholds in all boundary-centered balls throughout some time neighborhood. Each open time window contains such an interval, and on every prefix one can simultaneously see magnetic change. A dense Gδ alone does not imply a set of full or even positive Lebesgue measure.

## Compare physical section currents with winding currents using absolute charge conservation

[The relative current theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionRelative.lean) uses the conserved absolute charge weight of all six populations. Its inventory in the union of the two release layers is exactly the launch inventory there. The resulting ceiling for section throughput is independent of the magnetic amplitude, kinetic momentum cap and scattering rates. A geometric constant times the SI conversion divided by the reference winding amplitude bounds both the band mean at every time and the ten-second mean on a selected section relative to each nonzero physical winding current. The ratio does not deteriorate with dilation. Its smallness at fixed permittivity remains a separate question.

## Protect one winding and all operating records across finite lists of launch settings

[The common-scale theorem](../../PlasmaLean/Design/CircularMovingGraphRelPerturbScenarios.lean) chooses the two homogeneous cells for every allowed reaction setting first. Given fixed positive permittivity, any finite list of settings and scattering rates and any four positive error tolerances, a common positive perturbation radius and every sufficiently large physical dilation work for the whole list. The observer and sensors may depend on the setting. For every permitted collar profile and every complete realization, [the record](../../PlasmaLean/Design/CircularMovingGraphRelPerturbRecords.lean) retains the protected magnetic tori, equilibrium in the core, calibrated transport, wall and heat accounting and uniform electric, magnetic, stress and weak force estimates. This is an observable guarantee for the specified family. It does not require uniqueness or bound the distance between two arbitrary weak solutions. All 151 downstream modules passed a separate strict rebuild.

## Transfer ten-second gain and transport to every allowed collar perturbation

[The measured collar theorem](../../PlasmaLean/Design/CircularMovingGraphRelPerturbMeasured.lean) fixes a positive launch tolerance before choosing scale or profile. A measurable angular weight odd under each momentum coordinate reflection may vary arbitrarily inside one light-second of either pressure interface. Equality of the measured launch moments and untouched backward cones suffice for the original local kinetic comparison. For every safe plant a common observer gives the calibrated gain at least 16.3396, the strictly larger mass-defect ratio and the operational transport test. Every allowed profile has a complete realization, and each such complete trajectory admits simultaneous SI measurements. The argument applies to the specified approximation limits. Uniform survival for changes throughout the plasma has a separate proof. A strict build checked 1,491 affected modules.

## Separate particle current and displacement on physical meridional sections

[The section theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionDevice.lean) separates the charged particle current from the displacement contribution through actual half-planes. A macroscopic band of offsets meets protected core disks of area π(hD)² at physical scale D. The displacement flux has an absolutely continuous representative with derivative minus the particle current for almost every offset. The representative agrees with the slice integral almost everywhere in offset at each prescribed time, simultaneously for any countable schedule. A single good section has whole-pulse absolute particle throughput bounded by a constant times D, so throughput per disk area tends to zero. A separate estimate controls the exceptional offsets. This does not establish a pointwise bound on a prescribed section or smallness relative to the winding current.

## Prove scalar pressure must change on positive volume in every pulse interval

[The pressure obstruction](../../PlasmaLean/Design/CircularMovingGraphRelStressObstruction.lean) holds even with an evolving electromagnetic field. A compactly supported weak momentum balance with bounded source cannot sustain an outward normal flux bounded below on the entire occupied set. Localized exponential probes defeat such a bound. On the common momentum cap, absolute continuity and the density ceiling promote a positive scalar pressure floor to a directional one. Applied to the five charged channels including fast helium, every nonempty time window inside the pulse contains an open interval with a fixed positive discrepancy in one third of the stress trace on a fixed positive volume in the thirteen-light-second collars. Both thresholds can depend on the run and window. Every positive prefix also contains an interval with simultaneous changes in magnetic field and pressure, possibly on different spatial sets. This rules out persistent stepped kinetic pressure in this class and leaves the exact protected core intact.

## Prove uniform ten-second continuation for anisotropic launch distributions on one device

The [same reference device](../../PlasmaLean/Design/CircularMovingGraphRelPerturbDevice.lean) now gives kinetic continuation for nonzero changes of the launch. For each sufficiently large cap and each allowed sensor radius, there is a positive relative tolerance before the final dilation. All admissible angular profiles in that tolerance have a [weak pulse with both energy identities](../../PlasmaLean/Design/CircularMovingGraphRelPerturbBurn.lean). A diagonal choice of vanishing perturbations would preserve the translated limits of the high-momentum estimate, which proves [uniform survival](../../PlasmaLean/Design/CircularMovingGraphRelPerturbUniform.lean). The class includes [independent bounded functions for the three measured species](../../PlasmaLean/Design/CircularMovingGraphRelPerturbAmplitude.lean). This gives nonlinear existence under perturbations. Uniqueness, orbital stability and thermal performance for arbitrary profiles require separate arguments. The strict downstream rebuild passed for 1,215 modules, and the full Lean 4.37 axiom check covered 111,177 declarations.

## Choose launch bounds before the angular perturbation and recover the SI counts

The [common phase ceiling](../../PlasmaLean/Design/CircularMovingGraphRelPerturbCommon.lean) covers the reference data, the two homogeneous comparisons and every modulated launch with relative amplitude at most one. The regularized source is independent of the angular profile. Perturbations in [the unit collar](../../PlasmaLean/Design/CircularMovingGraphRelPerturbCollar.lean) can be nonzero while leaving every required interior comparison ball unchanged. The [initial particle counts](../../PlasmaLean/Design/CircularMovingGraphRelPerturbCounts.lean) agree in SI units for every cut. These preparations precede the survival estimate for the nonlinear evolution.

## Construct anisotropic kinetic perturbations preserving current and every stress component

The [perturbations](../../PlasmaLean/Design/CircularMovingGraphRelPerturbProfile.lean) are odd in each momentum coordinate. Their relative amplitudes can vary measurably with position, species and momentum radius. Orthogonal reflections cancel the changes to [number, momentum, current, energy and stress](../../PlasmaLean/Design/CircularMovingGraphRelPerturbPhysics.lean). They preserve the [pressure in pascals](../../PlasmaLean/Design/CircularMovingGraphRelPerturbPressure.lean) and can [change the distribution](../../PlasmaLean/Design/CircularMovingGraphRelPerturbNonzero.lean) on any positive-volume inner patch. Vanishing relative errors preserve the [translated local launch limits](../../PlasmaLean/Design/CircularMovingGraphRelPerturbLimit.lean). These are statements at launch and in the limit. Positive-time control needs the evolution equations.

## Prove zero signed transport in the marked core and enclose the moving layers by vacuum probes

[One observation plan](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiagnostics.lean) gives the exterior probes, moving layers and protected cuts on a single experiment. On [both marked cells and all smaller cuts](../../PlasmaLean/Design/CircularMovingGraphRelSpatialAnchorFlux.lean), every subinterval has zero signed thermal particle and laboratory energy flux, with the actual rates zero almost everywhere and normal electric reading zero. Inventory changes by the measured burn and the [energy identity](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStill.lean) retains deposition, radiation and the signed sink. The magnetic field changes on positive volume in the pressure collars arbitrarily soon. In [an enclosing exterior band](../../PlasmaLean/Design/CircularMovingGraphRelSpatialExteriorPeriod.lean) all the poloidal Ampère periods remain zero. They measure the sum of conduction and displacement currents. Signed transport permits individual crossings.

## Prove that the magnetic field must change when the pressure sheets are released

For [any such release](../../PlasmaLean/Design/CircularMovingGraphRelSpatialObstruction.lean) and any positive initial interval within the pulse, there is a nonempty open subinterval on which the field at every time differs from its launch value on a subset of positive vessel volume. A [stationary Maxwell field](../../PlasmaLean/Design/CircularMovingGraphRelSpatialObstructionGraph.lean) would have a square-integrable curl, inconsistent with the [one-sided traces at the pressure jump](../../PlasmaLean/Design/CircularMovingGraphRelSpatialObstructionJump.lean). The result is local to this launch and release with regular volume sources. It leaves the protected tori, undisturbed core and normalized estimates intact.

## Join the protected kinetic pulse and all measured cuts on a single device

The [ten-second existence theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpatialTenSeconds.lean) chooses one reference winding, two marked surfaces, equilibrium and ideal wall. [The plan](../../PlasmaLean/Design/CircularMovingGraphRelSpatialAnchoredPlans.lean) includes the two actual dilated marked cells at positive distinct volume fractions, both pressure faces and all intermediate cuts. [One record](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDeviceRecord.lean) combines the continuing tori and pressure in the undisturbed core, thermal observations, gain, SI heat accounting, wall readings and residual estimates. For any positive tolerances on the normalized squares of the three deviations and the [weak force residual](../../PlasmaLean/Design/CircularMovingGraphRelSpatialAfterReleaseForce.lean), [a realization](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDeviceExperiment.lean) exists beyond any prescribed size. This is a large-scale launch and release theorem with a fixed ideal wall and local controller. It gives no pointwise equilibrium across released layers, perturbation stability of the nonlinear system, practical upper scale or electrical gain.

## Derive passive wall readings and a finite local heat budget on the measured pulse

[Wall isolation](../../PlasmaLean/Design/CircularMovingGraphRelSpatialWallPulse.lean) gives 300 K and zero peak incident flux during the ten seconds for an initially uniform, insulated finite thermal network with reciprocal passive links and no independent heat sources. The source and wall are nonempty, but the pulse has no time to reach the wall. The [two-patch example](../../PlasmaLean/Design/CircularMovingGraphRelSpatialWallExample.lean) uses measured free-free radiation. A separate [local heat store](../../PlasmaLean/Design/CircularMovingGraphRelHeatUniform.lean) can absorb the controller output below a preassigned positive temperature rise with finite capacity proportional to the enclosing volume. [Energy conservation in joules](../../PlasmaLean/Design/CircularMovingGraphRelHeatBalance.lean) counts radiation at emission. These statements assume immediate local transfer into an ideal reservoir, no feedback, no leakage, no parasitic loads and light-speed causality. They provide no physical transfer hardware, reset cycle or net electrical gain.

## Preserve both current-free tori and exact core force balance during the pulse

[The marked pair](../../PlasmaLean/Design/CircularMovingGraphRelSpatialPersistent.lean) retains its embedded current-free transform throughout the nonlinear ten-second pulse whenever it clears the two causal layers. Every fixed pair in the open core eventually clears them. [The undisturbed representative](../../PlasmaLean/Design/CircularMovingGraphRelSpatialUndisturbed.lean) leaves the trajectory and phase cells unchanged. On this open core the magnetic representative is unique among continuous ones, the electric field vanishes and the [actual charged stress](../../PlasmaLean/Design/CircularMovingGraphRelSpatialCoreBalance.lean) is isotropic at the launch pressure almost everywhere on each time slice. For the whole vessel the [squared field and pressure deviations](../../PlasmaLean/Design/CircularMovingGraphRelSpatialAfterRelease.lean) divided by the cube of the scale are bounded uniformly by constants times its reciprocal. At launch [volume beta](../../PlasmaLean/Design/CircularMovingGraphRelSpatialBeta.lean) is unchanged in SI units. The outer circulation stays zero under dilation, but [the inner sheet current](../../PlasmaLean/Design/CircularMovingGraphRelSpatialPeriod.lean) grows without bound for a fixed reference design. This gives no uniform current bound on that sheet or global perturbative stability after release.

## Control measured transport on every time window and scale the ideal wall dynamics

[Signed budgets](../../PlasmaLean/Design/CircularMovingGraphRelSpatialBudget.lean) on every positive cut use the observed normal electric field. For each pair of times the actual current traces give D, T and electron loss after fuel consumption, and the thermal trace gives net loss after work, sinks and subtraction of directed energy. The bounds on these totals are independent of a transport split. [Changing representatives](../../PlasmaLean/Design/CircularMovingGraphRelSpatialCanonicalSynchronized.lean) preserves the cuts and histories. The [linear ideal evolution](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDynamic.lean) is a unique global group on the physical dilates, with conserved energy, bounds on magnetic and compression terms, interface heights and velocity, and finite-time displacement control. It treats the unforced fixed-wall equilibrium. It does not establish stability of the nonlinear burn after release.

## Recover the pointwise magnetic launch and exact energy at every observed time

The [canonical family](../../PlasmaLean/Design/CircularMovingGraphRelSpatialCanonicalWall.lean) fixes the actual SI magnetic representative on the whole initial slice. Each complete trajectory admits such a metered representative with unchanged phase cells, after allowing an enlarged uniform ceiling. For nonnegative inverse-cube coefficients and a continuous winding field, [the two energy laws](../../PlasmaLean/Design/CircularMovingGraphRelEveryEnergyRun.lean) now evaluate particle energy on those actual cells at every time. With or without the static winding offset, stored energy is absolutely continuous and its decrease on each interval equals the integral of the actual loss. The derivative identity is almost everywhere. These statements give neither post-release magnetic surfaces nor a cooling device.

## Measure the gain and alpha reserve on the same physical pulse

[The quantified family](../../PlasmaLean/Design/CircularMovingGraphRelSpatialQuantified.lean) gives calibrated absorbed gain at least 16.3396, strict excess over that number with the nominal mass defect, and a positive deposition reserve on every positive prefix. [The cut event counts](../../PlasmaLean/Design/CircularMovingGraphRelSpatialEvents.lean) use the kinetic event rate on each region. [The SI winding](../../PlasmaLean/Design/CircularMovingGraphRelSpatialLaunchSI.lean) yields the pointwise launch torus equations for the canonical field and agrees with the weak initial field almost everywhere. [The SI wall form](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStability.lean) includes the amplitude conversion and the unique minimizing vacuum response. The operating theorem still prescribes the plant and the fixed wall.

## Prove ten-second spatial performance on the pressure-matched winding

The [joint theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpatialOperating.lean) uses the same winding, fixed conducting wall and two zones for the stable launch and the spatial operating test. [CompleteBurn.operating](../../PlasmaLean/Design/CircularMovingGraphRelSpatialPassed.lean) supplies actual metered solutions at every sufficiently large dilation. The common observation retains the [specified safe plant](../../PlasmaLean/Design/CircularMovingGraphRelOperationPlantPlan.lean), fields and charge. Passed gives calibrated absorbed gain at least 16 and the prefix budgets. The size threshold is existential. Plant safety and physical heat removal remain external, and launch stability gives no nonlinear stability theorem after release.

## Prove exact locality at each time on a fixed winding

At any fixed positive dilation admitting the full solution, the [microscopic locality theorem](../../PlasmaLean/Design/CircularMovingGraphRelOperationMicroscopic.lean) identifies the plasma beyond a buffer of width 13 in units with light speed one. The [cone estimate](../../PlasmaLean/Design/CircularMovingGraphRelOperationAgreement.lean) passes to the weak limit on unit balls. Continuous test pairings give the same result on every time slice. A countable subcover gives the core, shell and vacuum assertions on each slice. The [SI construction](../../PlasmaLean/Design/CircularMovingGraphRelOperationComplete.lean) recovers the actual fields, thermal laws and reference powers with one ceiling before dilation. The next step assembles the common observation and its response to a prescribed safe plant.

## Recover the SI Gauss law and uniform fields on the full pulse

The [measured Maxwell field](../../PlasmaLean/Design/CircularMovingGraphRelSpatialMeasured.lean) of a complete run has a bound independent of dilation, on every time slice. [Gauss law](../../PlasmaLean/Design/CircularMovingGraphRelEveryGaussRun.lean) uses the same field, six kinetic densities and SI units. The [local powers](../../PlasmaLean/Design/CircularMovingGraphRelOperationUniform.lean) obey the thermal source equations and uniform bounds. [Spatial scaling](../../PlasmaLean/Design/CircularMovingGraphRelOperationScale.lean) preserves the microscopic locality condition. It remains to prove this condition for the kinetic solution at each fixed large dilation and compare the homogeneous powers.

## Recover every time slice and test the spatial moment equations

The [every-time reconstruction](../../PlasmaLean/Design/CircularMovingGraphRelEveryTrace.lean) gives a common measurable cell representative at every time including both endpoints under the phase bounds and singular-rate hypotheses. Its pairings with smooth compact tests are continuous. The [spatial equations](../../PlasmaLean/Design/CircularMovingGraphRelSpatialEquation.lean) transfer the weak law to linked moments and the [local power estimates](../../PlasmaLean/Design/CircularMovingGraphRelOperationMeter.lean) bound events, deposition and extraction on the phase box. The SI operating test still requires the combined source, field and locality statements.

## Prove full duration self-consistent transport and both energy identities on the winding

The [calibrated winding family](../../PlasmaLean/Design/CircularMovingGraphRelRetardedCompleteCoil.lean) now admits unsmoothed six-species transport through ten time units. [CompleteBurn.inverse_cube](../../PlasmaLean/Design/CircularMovingGraphRelRetardedCompleteCubic.lean) allows independent nonnegative coefficients. The field bound is chosen before the momentum stop. A small high-momentum cone average is sufficient by the split retarded estimate. Continuity removes the exceptional times center by center. On every strict prefix this gives a uniform bound. The fixed-cap estimate pays for the shrinking final interval, ruling out contact. Arbitrarily fine approximations then survive at each sufficiently large fixed dilation. [CompleteRun](../../PlasmaLean/Design/CircularMovingGraphRelRetardedCompleteRun.lean) retains the sample, physical source, raw and stationary coil energy identities. Operational performance in SI units still requires its own spatial transfer.

## Control high momentum light cone averages uniformly in the observation point

The [uniform tail bound](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancyHighScan.lean) holds on every strict prefix of a limiting stop time. It uses [the support inherited from the planar sequence](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancyLowPhase.lean), independent of the stopping radius and column length. Extracting at any sequence of offending centers gives small lateral mass for both physical sheet jumps and all flat limits. Polar integration with a thin apex removed makes the cone integral of the doubled spatial probe small, uniformly in the observation point for almost every time for each center. The split angular, source, work and tangential estimates keep only the high momentum mass multiplied by constants depending on the stop. Combining these estimates and excluding a three-dimensional stop remain open.

## Close the Maxwell and variation inputs at both physical pressure sheets

The [physical sheet theorem](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancySheetObserve.lean) now gives one subsequence with local strong phase convergence on every compact patch inside the launch column. The field convergence holds on the original sample. The Gauss laws follow from tested local continuity, a neutral launch and tangential step data. The translation estimates come from the two actual seed pairs for any positive prefix up to ten. [Sheet](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancyUniformSheet.lean) and [flat](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancyUniformFlat.lean) cone estimates handle all six gases. The high momentum versions require a support bound on the reference. Removing the three-dimensional stop remains open.

## Derive strong local sheet comparison from Maxwell and translation estimates

The [sheet comparison](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancySheetBulk.lean) constructs the signed Maxwell light identity with a single enlarged source radius. It proves vanishing of both common discrepancies and strong convergence on all compact subsets with $|z|+τ≤Z$, conditional on the physical Maxwell and translation inputs. The [Maxwell solution](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancyActualMaxwellSolution.lean) follows from charge continuity and a solenoidal magnetic launch. [Flat cases](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancyFlatCases.lean) include escape to infinity. The [cone trace estimate](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancyUniformTail.lean) reduces M27 to local bulk convergence, bounds and tested evolution at a fixed momentum cap. Applying these results to the same physical launches and removing the cap stop remain open.

## Glue the physical wedge representatives and verify comparison on every compact patch

The [countable gluing argument](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancyCommonFamily.lean) uses agreement of local field extensions. A [common sheet subsequence](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancySheetAcross.lean) supplies the wedge representatives and both annular comparisons for every compact patch under the launch assumptions. The [weak curl equations](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancyActualMaxwellEvolution.lean) apply to energy-space representatives. The local Maxwell application, including both Gauss laws, remains open.

## Derive the physical kinetic identity and exterior agreement at both sheets

[The local kinetic equation](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancyLabKinetic.lean) gives tensor-test balance for the extracted phase and its raw source. The proof uses overlap of local Maxwell extensions. At both sheets the [exterior comparison](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancyExteriorActual.lean) applies under alignment, launch, inventory, and sensor bounds. A [single reaction bound](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancyExteriorAcross.lean) suffices on all patches. The weak physical Maxwell laws and common wedge representatives remain to be supplied.

## Prove the oriented planar laws and reduce the cone estimate to two local solutions

Both the [Maxwell equations](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancyPlaneMaxwellSolution.lean) and [kinetic identity](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancyRetardedSheet.lean) now hold for the lifted planar solution. The [paired comparison](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancyMaxwellPair.lean) supplies the light witness from local solutions with a common launch, agreement on the transition zone, and uniform discrepancy and force bounds. Its application to the extracted three-dimensional solution remains open.

## Derive both light probes from the weak Maxwell equations

The [backward test](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancyWaveInt.lean) gives the spherical representation on a compact cylinder for integrable fields and sources with zero initial traces. The [two signed light probes](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancyTwoProbes.lean) use the charge and current of the same signed phase density. The [one-dimensional launch](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancyPlaneMaxwellLine.lean) satisfies both endpoint identities. Passing the three-dimensional equations to the limit and identifying the signed source and transport laws remain open.

## Derive conditional rigidity from tube comparisons and signed light identities

The [coupled cone comparison](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancyRigidity.lean) closes given agreement with compact tube representatives and the local Maxwell and kinetic witness. [Identification](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancyIdentify.lean) yields strong local convergence of both phase densities and fields. The [backward wave cancellation](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancyWave.lean) is verified. Actual wedge support and the two signed identities remain open.

## Transfer both annular comparisons to planar cone inputs

A [measured prefix](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancyTubePrefix.lean) gives the required tube comparison when the chosen planar discrepancy and field representatives agree on it. Across the compact tubes this yields both cone inputs. [The signed light probe](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancyRetardedVertex.lean) controls almost every vertex given a Maxwell probe identity, kinetic balance and moment bounds. The exterior quadratic comparison, actual retarded identities, tube agreements and mass-law recovery still need to be combined.

## Remove comparison smoothing on each kinetic annulus

For a matched launch and a bounded limiting field the [second limit](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancySecond.lean) yields the absolute inequality to any tolerance, with arbitrarily fine spatial gradient scales. No limit of the weighted gradients is asserted. The [observed pair bound](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancyFieldRun.lean) and [localized quadratic source cost](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancyExteriorCost.lean) are also checked. Identifying the resulting weak mass inequalities with the cone inputs, exterior vanishing and the retarded field inequality are outstanding.

## Pass the stopped kinetic comparison to its limit at fixed smoothing

The first limit now combines the reaction bound, physical source, angular jumps, field convergence and weak absolute discrepancy. The [initial comparison](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancyLaunch.lean) has both successive limits for matched launches. [Rotation of the test](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancyRotateStage.lean) and [spherical closure including the corrected test cost](../../PlasmaLean/Design/CircularMovingGraphRelColumnWedgePacketSpherical.lean) are separate results. Shrinking the comparison smoothing, verifying the two mass laws and proving the retarded field bound remain open.

## Control the physical reaction and field terms on compact comparison windows

The [stopped winding tests](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancyRun.lean) now hold on every shorter prefix. The source discrepancy is controlled by the weighted phase discrepancy with a single constant across the masks and approximants. The [field gradient bound](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancyGradient.lean) replaces the derivative of the compact comparison by the spatially smoothed derivative up to a vanishing error. The [cone packets](../../PlasmaLean/Design/CircularMovingGraphRelColumnWedgePacketCone.lean) take conditional mass laws. The extra cost from differentiating the corrected test in the field discrepancy still needs to enter these laws. The full two limits and retarded field estimate remain open.

## Prove translated absolute comparison for finite jumps with the physical source

The measured shifted inequality holds on every prefix reached by a pulse, against nonradial tests and compact smooth comparison profiles. The [raw source representatives](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancySourcePulse.lean), [convergence of the dual transport terms](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancyAction.lean) and [removal of the radial cutoffs](../../PlasmaLean/Design/CircularMovingGraphRelColumnWedgeRemove.lean) are available. The last step still assumes the corresponding masked inequalities. Passing the full comparison to the limit and deriving the retarded field bound remain open.

## Construct compact smooth comparison profiles for arbitrary oriented interfaces

Rotate both position and momentum using a proper rotation and use the exact volume preserving chart. The [angular generator](../../PlasmaLean/Design/CircularMovingGraphRelColumnSheetLap.lean) and [raw reaction](../../PlasmaLean/Design/CircularMovingGraphRelColumnSheetReactionLaw.lean) commute with this operation. The [joint approximation](../../PlasmaLean/Design/CircularMovingGraphRelColumnSheetApproximation.lean) controls initial density, interior density, kinetic residual and the momentum derivative error relative to the spatial smoothing on a single sequence in each compact annulus. Compact localization preserves all four limits. The passage through the approximate flight comparison is still needed.

## Extract the common absolute discrepancy and remove annular cutoff errors

One subsequence for all species gives a bounded nonnegative discrepancy that dominates the absolute difference of limiting densities. The discrepancy converges against every integrable test on the capped slab. The [smooth planar comparison](../../PlasmaLean/Design/CircularMovingGraphRelColumnCausalApproximation.lean) has a small classical residual on all shorter prefixes. In the [cutoff argument](../../PlasmaLean/Design/CircularMovingGraphRelColumnWedgeRemoveWeak.lean) the rotation generator commutes with a radial mask while the remaining momentum force costs at most a constant times the squared cutoff radius. Application still requires the local comparison inequality with the mask in place.

## Recover the full planar kinetic equation strongly on compact annuli

The physical spatial mollifications have vanishing local L¹ residual for the original planar flow, inverse-cube angular operator and unsmoothed source on a common path for all six species. Extract a weak rotation derivative on a larger compact set and use [rotation covariance](../../PlasmaLean/Design/CircularMovingGraphRelColumnSpinCovariance.lean) to move one of the two derivatives onto the density. The remaining error converges in L². The zero-rate case is exact. [Causal averaging](../../PlasmaLean/Design/CircularMovingGraphRelColumnCausalProfile.lean) supplies jointly smooth profiles with the exact spatially smoothed initial value. The three-dimensional comparison and removal of its momentum cutoff are separate steps.

## Reduce comparison to smoothed local inequalities and prove annular Kato and wedge estimates

Use the proved translation bounds to integrate smoothed momentum gradients against the peak over the normal coordinate. This dispenses with slicing a variation measure. The cone conclusion still requires local ordinary and dyadic inequalities, wedge support, cutoff comparison and a retarded field inequality. The [general Kato inequality](../../PlasmaLean/Design/CircularMovingGraphRelRetardedCompare.lean) moves the jump onto compact weights. Its generator converges uniformly on fixed annuli. [Wedge probes](../../PlasmaLean/Design/CircularMovingGraphRelColumnWedgeLaw.lean) now have the physical field estimate, and the angular dissipation gives a local square bound for weak extraction.

## Prove planar variation and uniform momentum gradient bounds at both physical interfaces

[Multiplier.interfaces](../../PlasmaLean/Design/CircularMovingGraphRelColumnMultiplierInterfaces.lean) closes N-473 (4) and the mollifier form (13) for the same two physical planar solutions that satisfy the tested equations and the exterior and front comparisons. [Multiplier.slot](../../PlasmaLean/Design/CircularMovingGraphRelColumnMultiplierSlot.lean) proves each integrated estimate and [Multiplier.realized](../../PlasmaLean/Design/CircularMovingGraphRelColumnMultiplierRealized.lean) inserts the raw source bound and combines all six. The flat run has no logarithmic cost. In the dyadic run only the slots with positive scattering need inverse quadratic weights. [Variation.gradient_estimate](../../PlasmaLean/Design/CircularMovingGraphRelColumnGradientUniform.lean) works on one set of times for every dyadic weight, every smaller momentum width and normal widths from zero to one. This supplies the mollified gradient estimate needed in place of sliced variation in N-471 (M9). [Comparison.raw](../../PlasmaLean/Design/CircularMovingGraphRelColumnReactionCompare.lean) proves (M21) for two packed cells. The three-dimensional weak–strong comparison remains open.

## Control all reaction differences including moving daughter products

[Gain.realized](../../PlasmaLean/Design/CircularMovingGraphRelColumnGainActual.lean) proves N-473 (7) for the actual controlled reaction, including both moving daughter distributions. A single exceptional time set works for every pair of scales and all six weight choices. The proof uses the product charts and the Tau Ceti translation estimate along segments. [Multiplier.uniform_point](../../PlasmaLean/Design/CircularMovingGraphRelColumnMultiplierUniform.lean) bounds the physical probe by the variation, source, and moving-front and cutoff costs. [Multiplier.translations](../../PlasmaLean/Design/CircularMovingGraphRelColumnCombineTranslations.lean) now needs the individual integrated slot estimates and the source estimate. [Variation.grad_bound](../../PlasmaLean/Design/CircularMovingGraphRelColumnChainGradient.lean) deduces the momentum mollifier estimate (13) from a translation bound. The slot estimates still need the final integration of the pointwise inequality.

## Split the physical adjoint and reduce the variation estimate to birth gains and integration

[Multiplier.split](../../PlasmaLean/Design/CircularMovingGraphRelColumnMultiplierSplit.lean) separates the adjoint of the actual two-point probe. The rotation of its kernel and radial cutoff vanishes. The drift difference is controlled on the full normal line by the separation plus the moving strip indicator. [Rim.terminal](../../PlasmaLean/Design/CircularMovingGraphRelColumnRimTerminal.lean) chooses a finite normal cutoff for every species and time. At separations at most half the squared weight scale the inner error stays bounded. [Direct.realized](../../PlasmaLean/Design/CircularMovingGraphRelColumnReactionActual.lean) reduces the physical source estimate to the gated daughter gains. [TestBound.ae_le](../../PlasmaLean/Design/CircularMovingGraphRelColumnWindow.lean) proves the backward time test implication and [Variation.translated_limit](../../PlasmaLean/Design/CircularMovingGraphRelColumnChain.lean) proves the passage from variation bounds to simultaneous translation estimates. Those implications still need the integrated two-point inequality with the source estimate inserted.

## Control both moving fronts and test all mixed scattering slots

[FrontPair.interfaces](../../PlasmaLean/Design/CircularMovingGraphRelColumnStripInterfaces.lean) proves the two-point strip estimate (11) of N-473 on the same planar solutions as the exterior comparison. This covers both pressure steps, both propagation directions, six gases, and either entropy floor. The flat weight costs a constant and the inverse quadratic weight costs a logarithm for separations sufficiently small relative to the weight scale. [Multiplier.issued](../../PlasmaLean/Design/CircularMovingGraphRelColumnMultiplierIssued.lean) uses the actual smoothed electric correction or the plain weight, includes the launch cost of all three jumps and allows zero scattering. [Variation.derivative_control](../../PlasmaLean/Design/CircularMovingGraphRelColumnVariationKernel.lean) controls differences against the differentiated kernel by the original average. The source estimate, transport of the cutoff and the uniform bound as separation tends to zero remain to be joined.

## Remove smoothing from the paired inequality and the Kato law

[The paired inequality](../../PlasmaLean/Design/CircularMovingGraphRelColumnPairedRecover.lean) now holds directly on the realized density, physical source representative and actual launch for each positive inverse cube slot. The test retains a positive pair separation. Both the inverse square weight and the unit weight are allowed. [The Kato law](../../PlasmaLean/Design/CircularMovingGraphRelColumnKatoLaw.lean) also reaches zero momentum for radial compact comparators, including collisionless slots. Pair test construction, physical comparison profiles and closing the variation inequality are separate requirements.

## Absorb unequal rates and test a radial front profile

[The paired estimate](../../PlasmaLean/Design/CircularMovingGraphRelColumnPairedUpper.lean) combines the electric floor identity, unequal rotation rates and the angular error at finite widths. [Front comparison](../../PlasmaLean/Design/CircularMovingGraphRelColumnKatoFront.lean) tests the smoothed density against a radial profile for the physical fields. Integrating the bound and passing to the true two-point variation remain separate tasks.

## Bound weighted angular dissipation on common smoothing scales

[The uniform estimate](../../PlasmaLean/Design/CircularMovingGraphRelColumnEnergyFinal.lean) holds for both radial profiles and all six inverse cube slots including zero rates. For each target annulus, finite normal interval and ε it gives one common smoothing sequence and annular cutoff. The constant in front of 1 + log(1/ε) is independent of the interval and inner radius. [The integrated paired balance](../../PlasmaLean/Design/CircularMovingGraphRelColumnPairedLawActual.lean) applies to the realized solution at fixed widths. These estimates do not yet give the limiting variation or the discrepancy Kato inequality.

## Integrate the annular square law and control both smoothing errors

[The integrated square identity](../../PlasmaLean/Design/CircularMovingGraphRelColumnIntegratedLaw.lean) now includes the actual launch, transport, scattering, both commutators and the physical source at fixed smoothing widths. A common sequence for all six slots drives the drift error to zero in local L¹ and the angular error to zero in local L² on each fixed compact annulus. The harmonic drift estimate and simultaneous rotation identity hold on smooth inputs. Combining the bounds and removing the cutoffs in the variation argument remain open.

## Derive the smoothed kinetic equation on each annulus

[The time trace](../../PlasmaLean/Design/CircularMovingGraphRelColumnConvectionTrace.lean) now applies at every annular center of a realized planar solution, with its physical source and a smooth core extension of its inverse cube rate. Further results give spatial integration by parts, the square identity at fixed time, local angular error convergence, and a front strip estimate conditional on the Kato inequality. Deriving that inequality and integrating the energy and two-point estimates remain open.

## Control the adjoint on the actual planar wave fronts

For the planar solution itself, smooth the incident step on strips of width η and convolve the Lipschitz driven field. For positive inverse-cube scattering the corrected weight now satisfies the estimate in N-473 (10) almost everywhere, uniformly over the larger weight scales. The [time chain rule](../../PlasmaLean/Design/CircularMovingGraphRelColumnTimeChainTest.lean) applies to two localized moments with independent exceptional sets. The [rotation identities](../../PlasmaLean/Design/CircularMovingGraphRelColumnAverageRotate.lean) commute the angular generator with spatial integration. The [transport](../../PlasmaLean/Design/CircularMovingGraphRelColumnDivergence.lean) and [angular](../../PlasmaLean/Design/CircularMovingGraphRelColumnAngularMean.lean) kernel differences have zero mean. Translation continuity controls the drift error for locally Lipschitz fields. The two jump strips and the full integrated proof remain separate obligations.

## Test the weak column at two independent smoothing scales

Every translated smooth product average has a time primitive with the correct launch and physical source. At fixed time its first two spatial derivatives can be taken on the kernel. The [measurable source](../../PlasmaLean/Design/CircularMovingGraphRelColumnSourceRep.lean) uses the Tau Ceti joint representative theorem. The [angular formulas](../../PlasmaLean/Design/CircularMovingGraphRelColumnRotationBound.lean) and [radial integral](../../PlasmaLean/Design/CircularMovingGraphRelColumnWeightIntegral.lean) give a momentum-product estimate and the exact single logarithm. For a positive inverse-cube coefficient the [adjoint correction](../../PlasmaLean/Design/CircularMovingGraphRelColumnAdjointLine.lean) gives the bound of N-473 equation (10) assuming the smoothed field estimates. The integrated entropy and spatial uniqueness argument are still open in Lean.

## Put both pressure steps on the winding bounds and recover time traces

The [enlarged stopped construction](../../PlasmaLean/Design/CircularMovingGraphRelColumnLaunchCommonStop.lean) uses the same winding and physical reaction coefficient with bounds covering both entire radial trajectories. For each smooth product probe the planar weak law gives a Lipschitz time representative, the correct launch value and an almost-everywhere derivative given by the generator and the signed physical source. The angular [convolution identity](../../PlasmaLean/Design/CircularMovingGraphRelColumnRotation.lean) and [scalar absorption](../../PlasmaLean/Design/CircularMovingGraphRelColumnEntropyYoung.lean) start the direct [two-point variation argument](circular-two-point-variation.md). The coupled integral estimate and comparison with spatial solutions remain informal.

## Realize both planar pressure steps with the same calibrated populations

The [fuel paths](../../PlasmaLean/Design/CircularMovingGraphRelColumnCellFuelPath.lean) use the cumulative hazard of the surviving deuterium and tritium. Together with the other four densities they satisfy the [complete radial equation](../../PlasmaLean/Design/CircularMovingGraphRelColumnInventoryEvolution.lean). One phase bound and momentum radius cover both trajectories for the entire pulse. At any larger bounds and sufficiently large cap, with the calibrated reaction coefficient, both stepped planar launches now give weak solutions on all prefixes through time ten, including arbitrary nonnegative inverse-cube coefficients for the separate species. The same middle population occurs at both interfaces. On either side where t < |z| < Z − t the cell and the two fields equal the exact radial or vacuum state and the incident magnetic trace. The distant launch cutoff remains explicit. The comparison to translated three-dimensional solutions still requires a variation estimate.

## Identify the radial densities and physical reaction tests

A smooth compact radial density for each species determines a continuous six-species cell with the calibrated initial seed. Its time derivative is characterized by the measured source against compact probes. The [thermal paths](../../PlasmaLean/Design/CircularMovingGraphRelColumnThermalPaths.lean) implement the controlled electrons and slow ash. For any such pair of fuel paths, the [daughter paths](../../PlasmaLean/Design/CircularMovingGraphRelColumnDaughters.lean) represent the boosted helium and neutron emission measures and the [fusion law](../../PlasmaLean/Design/CircularMovingGraphRelColumnFusionLaw.lean) verifies the four nonthermal slots including transfer loss. Scaling the two fuel populations by the physical density gives the exact quadratic pair rate. The surviving fuel paths and the final six-species comparison are separate steps.

## Identify the exact plasma and field states in untouched planar cones

The [weighted comparison](../../PlasmaLean/Design/CircularMovingGraphRelColumnAgreement.lean) combines the Kato inequality with the normal Maxwell characteristics. A [single cone test](../../PlasmaLean/Design/CircularMovingGraphRelColumnConeWeight.lean) has sufficient time decay to absorb the driven field and the Lipschitz source costs. On either side of the sheet the [physical fields and phase](../../PlasmaLean/Design/CircularMovingGraphRelColumnUntouchedSide.lean) agree almost everywhere with the undisturbed magnetic profile and any smooth compact radial reference solving the homogeneous source ODE for that seed until the adjacent fronts arrive. The vacuum instance is unconditional for a realized launch with an empty right seed. Constructing the calibrated nonempty radial references and transferring the comparison to the whole winding remain outstanding.

## Complete the planar weak equation through the terminal time

The [terminal cutoff](../../PlasmaLean/Design/CircularMovingGraphRelColumnEndpoint.lean) extends the tested law to the full interval. The [inverse-cube theorem](../../PlasmaLean/Design/CircularMovingGraphRelColumnEndpointCube.lean) applies to every prefix, for arbitrary nonnegative species coefficients. This includes terminal-zero probes and gives no extra pointwise phase trace. For exterior identification the [Kato inequality](../../PlasmaLean/Design/CircularMovingGraphRelExteriorWeighted.lean) controls weighted phase deviations by the electric field on the actual trajectories, [lower semicontinuity](../../PlasmaLean/Design/CircularMovingGraphRelColumnDeviationStrip.lean) preserves this estimate, and [transport along rays](../../PlasmaLean/Design/CircularMovingGraphRelColumnRaysCurrent.lean) controls the driven limiting field by the same deviation.

## Construct the finite-time planar Maxwell and kinetic reference

[Column.realize](../../PlasmaLean/Design/CircularMovingGraphRelColumnRealize.lean) constructs a planar six-species solution for every finite positive time horizon, two admissible compact neutral seeds truncated at an arbitrary normal distance, a bounded tangential magnetic step and the stated angular rates. A [single threshold](../../PlasmaLean/Design/CircularMovingGraphRelColumnExtractEnvelope.lean) works for all trace pairs sharing the phase, momentum and field bounds. The [solution](../../PlasmaLean/Design/CircularMovingGraphRelColumnSolution.lean) retains the physical source, the Lipschitz driven field, the tested equation on every shorter interval and the actual approximating sequence with eventual strict continuation. [Wall initialization](../../PlasmaLean/Design/CircularMovingGraphRelColumnPrepareWall.lean) supplies common bounds for the three physical seeds. Exterior comparison, removal of the normal cuts near the interface and continuation of the curved winding remain separate.

## Prove the limiting product equation along a common auxiliary sequence

A single [extraction](../../PlasmaLean/Design/CircularMovingGraphRelColumnExtract.lean) handles both regularizations and the stopping times. On every shorter cylinder, [streaming convergence](../../PlasmaLean/Design/CircularMovingGraphRelColumnStreamingLimit.lean) combines almost everywhere field convergence with simultaneous momentum tests. The [product equation](../../PlasmaLean/Design/CircularMovingGraphRelColumnProductLaw.lean) has the raw reaction, the physical angular term and the true launch. [Continuation](../../PlasmaLean/Design/CircularMovingGraphRelColumnProjectTestContinue.lean) uses precisely this equation with the identified planar fields. Application to the common launch and comparison with the winding are separate steps.

## Identify planar limits of the actual stopped auxiliary trajectories

The [kinetic subsequence](../../PlasmaLean/Design/CircularMovingGraphRelColumnStopped.lean) provides simultaneous phase, current and tested source limits. [Identification](../../PlasmaLean/Design/CircularMovingGraphRelColumnLimit.lean) and [lifting](../../PlasmaLean/Design/CircularMovingGraphRelColumnLift.lean) give almost everywhere convergence of the observed fields in every shorter cylinder. [Localization](../../PlasmaLean/Design/CircularMovingGraphRelColumnKineticTested.lean) and [projection](../../PlasmaLean/Design/CircularMovingGraphRelColumnProjectTestLine.lean) convert physical three-dimensional product tests into the one-dimensional kinetic tests on the line. [Continuation](../../PlasmaLean/Design/CircularMovingGraphRelColumnContinue.lean) proves that a sufficiently large stop cannot be reached once those tests hold in the limit. Passage to the physical kinetic equation, comparison and the full winding continuation remain open.

## Share the kinetic compactness proof and identify the planar current

[Velocity averaging](../../PlasmaLean/Design/CircularMovingGraphRelSpectrumWinding.lean) and [tested limits](../../PlasmaLean/Design/CircularMovingGraphRelColumnSample.lean) now take a kinetic path in prescribed fields. This preserves all of the original winding results. The [projected path](../../PlasmaLean/Design/CircularMovingGraphRelColumnPath.lean) supplies its kinetic hypotheses and a [uniform local energy bound](../../PlasmaLean/Design/CircularMovingGraphRelColumnEnergy.lean). Transverse [averaging](../../PlasmaLean/Design/CircularMovingGraphRelColumnDescentMean.lean) and the [weak current limit](../../PlasmaLean/Design/CircularMovingGraphRelColumnWeak.lean) identify the line signal from the three-dimensional phase limit under the common cap. The [free waves](../../PlasmaLean/Design/CircularMovingGraphRelColumnFreeSquare.lean) converge locally in squared norm. The 409 affected modules were independently recompiled with warnings fatal and audited. The weak kinetic identity for the limiting fields and cap removal remain open.

## Prove compactness of the driven planar fields up to moving stops

The [stopped planar solution](../../PlasmaLean/Design/CircularMovingGraphRelColumnControl.lean) has a uniform current bound and derivative estimates for all five modes for inverse-cube angular rates. The [compactness theorem](../../PlasmaLean/Design/CircularMovingGraphRelColumnCompact.lean) gives locally uniform convergence to Lipschitz driven fields including moving endpoints. [Identification](../../PlasmaLean/Design/CircularMovingGraphRelColumnIdentify.lean) uses weak current convergence on shorter intervals, which still has to be proved for the actual sequence. Separately the [cone source bound](../../PlasmaLean/Design/CircularMovingGraphRelRetardedTraceUniformCone.lean) is uniform on fixed momentum annuli under a local field bound. Passage to the limiting kinetic equation, continuation and comparison remain open.

## Cancel transverse kinetic derivatives and control null current moments

For planar phase data the [transverse moment vanishes exactly](../../PlasmaLean/Design/CircularMovingGraphRelColumnCancel.lean) by differentiating constant translates in the weak pairing. The [null identity](../../PlasmaLean/Design/CircularMovingGraphRelColumnMomentIdentity.lean) and [current estimate](../../PlasmaLean/Design/CircularMovingGraphRelColumnCostCurrent.lean) cover the two light directions and the stationary mode at fixed cap. Their use with [the fourfold spatial average](../../PlasmaLean/Design/CircularMovingGraphRelColumnMix.lean) needs only the mass of the test after cancellation. Separately [the cone identities](../../PlasmaLean/Design/CircularMovingGraphRelRetardedTraceCone.lean) give local flux inputs for absolute and squared deviation from smooth comparators. Limit identification and strong comparison are outstanding.

## Prove a uniform positive planar lifetime and a conditional full field estimate

The [regularized reference](../../PlasmaLean/Design/CircularMovingGraphRelColumnReference.lean) exists for every two-sided launch, bounded measurable tangential magnetic profile and admissible gain. The same positive lifetime works for all small spatial kernels and all positive angular steps at each fixed momentum cap. [The observed fields](../../PlasmaLean/Design/CircularMovingGraphRelColumnWave.lean) agree on the entire reachable ball with the one-dimensional equations for the projected signal, and the [field bounds](../../PlasmaLean/Design/CircularMovingGraphRelColumnCeiling.lean) hold through the first stop. Independently, [the unsmoothed line estimate](../../PlasmaLean/Design/CircularMovingGraphPlanarAllFields.lean) now follows from the physical weak kinetic tests and phase bounds with no dependence of the field constant on that cap. Passing to those tests, removing the stop, and comparison with winding limits remain open.

## Construct planar launches and derive the local Maxwell wave formula

Finite [two-sided launch data](../../PlasmaLean/Design/CircularMovingGraphRelColumnLaunch.lean) with an arbitrary bounded measurable magnetic profile on the normal line give the hypotheses of local symmetry. [Two expanding balls](../../PlasmaLean/Design/CircularMovingGraphRelColumnBand.lean) bound the normal support of both particles and current. [The local wave formula](../../PlasmaLean/Design/CircularMovingGraphRelColumnDAlembert.lean) reduces a planar observation of the Maxwell group to the one-dimensional modes. [The physical source](../../PlasmaLean/Design/CircularMovingGraphPlanarRaw.lean) conserves charge and satisfies the kinetic cost estimate on admissible cells. The actual regularized pulse has [absolute deviation](../../PlasmaLean/Design/CircularMovingGraphRelRetardedTraceKato.lean) and [square deviation](../../PlasmaLean/Design/CircularMovingGraphRelRetardedTraceSquare.lean) estimates against smooth comparators. The cap-independent continuation argument and comparison to the limiting planar solution remain open.

## Prove exact local planar feedback in the auxiliary regularized problem

The [projected current](../../PlasmaLean/Design/CircularMovingGraphRelColumnProject.lean) is obtained by smoothing and sampling on the normal axis, then extending on a finite ball. The [coupled problem](../../PlasmaLean/Design/CircularMovingGraphRelColumnModel.lean) admits an exact solution with no assumption of planar PDE existence. For planar launch data the [translation argument](../../PlasmaLean/Design/CircularMovingGraphRelColumnSlab.lean) makes the projection redundant in the central cylinder. Only ordinary spatial convolutions remain there. The [local momentum estimate](../../PlasmaLean/Design/CircularMovingGraphRelColumnMomentum.lean) only uses fields on the occupied ball. Separately [Maxwell energy on the line](../../PlasmaLean/Design/CircularMovingGraphPlanarFieldEnergy.lean) holds for bounded measurable currents and magnetic profiles, and [convex comparison](../../PlasmaLean/Design/CircularMovingGraphRelRetardedTraceBalance.lean) holds for the actual regularized pulse. The planar limit, cap removal and comparison remain open.

## Include the imposed coil field in the endpoint energy balance

The [clearance theorem](../../PlasmaLean/Design/CircularMovingGraphRelGlobalEnergyTotal.lean) now accounts for the stationary winding on every sufficiently large dilation. Localized Maxwell propagation, vacuum curl and actual particle support keep the winding cross term constant. The same ShortBurn witnesses satisfy [CoilEnergy](../../PlasmaLean/Design/CircularMovingGraphRelRetardedCoilEnergy.lean) with the total magnetic field, all six rest energies and the unrestricted cooling integral. This is a spatially integrated identity. Separately, the [thin slab bound](../../PlasmaLean/Design/CircularMovingGraphRelRetardedTraceUniform.lean) reduces uniform cone traces to strong bulk phase convergence and bounded-source comparisons with smooth planar approximants. Those comparison hypotheses still need to be supplied.

## Bound the planar driven field from local energy and signed charge triangles

A [signed test of charge continuity](../../PlasmaLean/Design/CircularMovingGraphPlanarCharge.lean) replaces the charge inventory on an auxiliary circle. For neutral initial charge it controls the longitudinal field on the entire line. Together with the positive energy flux and the [actual six-species current](../../PlasmaLean/Design/CircularMovingGraphPlanarKinetic.lean) this gives M6 with a bound independent of the momentum cap, conditional on the line balance laws and Maxwell transport. The [ray energy identity](../../PlasmaLean/Design/CircularMovingGraphPlanarRay.lean) supplies a local ingredient of that verification. Constructing the planar comparison dynamics and identifying the dilated limit with them remain open.

## Prove the endpoint energy law and remove the sensors from the positive-time coil theorem

The [fixed-device limit](../../PlasmaLean/Design/CircularMovingGraphRelGlobalEnergyFixed.lean) preserves particle energy, actual whole-space cooling and the energy of the Maxwell history after subtracting the stationary winding. Strong global Maxwell convergence on interior prefixes gives the identity, and the [raw energy theorem](../../PlasmaLean/Design/CircularMovingGraphRelRetardedEnergy.lean) supplies a continuous scalar representative through the endpoints with nonnegative integrable cooling. [WholePulse](../../PlasmaLean/Design/CircularMovingGraphRelRetardedWhole.lean) states the kinetic and Maxwell laws directly without numerical sensors. The strengthened ShortBurn conclusion includes both, with an [inverse-cube specialization](../../PlasmaLean/Design/CircularMovingGraphRelRetardedCubic.lean) for six independent nonnegative coefficients, including zero. The endpoint assertion is for the scalar energy representative. It does not yet account for the static winding cross term or prove full-duration performance.

## Construct an unsmoothed weak six-species pulse on the calibrated coil family

The [coil theorem](../../PlasmaLean/Design/CircularMovingGraphRelRetardedCoil.lean) now carries [ShortBurn](../../PlasmaLean/Design/CircularMovingGraphRelRetardedShort.lean) on the same weak equilibrium and winding. After choosing an admissible momentum cap and rate law there is S strictly positive, at most ten, common to all sufficiently large device dilations and all larger sensor radii. Each such launch has a compact six-species weak solution coupled to one continuous Maxwell history. The source and loss agree with their unrestricted laws almost everywhere. Neither a surviving subsequence nor a prior solution is an input. The claim concerns a positive prefix. It leaves the prescribed ten-unit duration and the inhomogeneous performance test open. For the upgrade, the [initial cone estimate](../../PlasmaLean/Design/CircularMovingGraphRelRetardedStripInitial.lean) bounds discrepancy confined to a thin strip by a constant times the strip and kernel widths.

## Prove a uniform positive lifetime for the regularized six-species winding

The [Maxwell convolution transfer](../../PlasmaLean/Design/CircularMovingGraphRelRetardedDriven.lean) identifies the driven observations with the same kinetic light-cone integrals and a normalized doubled kernel. The [uniform estimate](../../PlasmaLean/Design/CircularMovingGraphRelRetardedField.lean) and Gronwall give M8 at a fixed momentum cutoff. For a positive target duration T, a cap L above Q and an inverse-cube rate bound on that cap, [StoppedRun.lifetime](../../PlasmaLean/Design/CircularMovingGraphRelRetardedLifetime.lean) gives a single positive time and a single field bound before first contact on every sufficiently large dilation. Both are uniform in smoothing, jump step and controller. The time is at least the minimum of T and the initial slack divided by one plus charge norm times the field bound. This removes the zero-stop possibility. The bound can grow with the cap, so survival through the full prescribed pulse still requires a separate argument.

## Control both free fields and each remaining kinetic cone term

The [two-sheet estimate](../../PlasmaLean/Design/CircularMovingGraphMaxwellCosineLaunch.lean) covers both free observations for every normalized kernel, all sufficiently large dilations and the entire time interval. The [ray collision estimate](../../PlasmaLean/Design/CircularMovingGraphRelRetardedAngularBound.lean) handles all positive jump steps with inverse-cube rates. Rotational cancellation on the multiplier leaves an integrable inverse square in momentum. The [launch and work estimates](../../PlasmaLean/Design/CircularMovingGraphRelRetardedWork.lean) use only the phase and momentum bounds and, for the work term, the instantaneous field supremum. The [source split](../../PlasmaLean/Design/CircularMovingGraphRelRetardedCaps.lean) separates the signed reaction from the angular contribution without paying the inverse jump step. The scalar Maxwell tests still need to be joined to this calculation, and the estimate must be closed in time.

## Derive the driven Maxwell and kinetic cone identities for the stopped pulse

The [Maxwell formula](../../PlasmaLean/Design/CircularMovingGraphMaxwellKirchhoffPulse.lean) now tests the actual difference between the history and its free part with every smooth compact vector field, using the integrated Gauss law to recover charge. The [free magnetic identity](../../PlasmaLean/Design/CircularMovingGraphMaxwellCosineMagnetic.lean) is also available. On the kinetic side the [integrated identity](../../PlasmaLean/Design/CircularMovingGraphRelRetardedBalance.lean) trades the normal derivative on each ray for a test of the Lorentz work, the entire net source and the initial moment. Joint continuity justifies changing angle and time. Rotation invariance of the sphere gives a [uniform tangential estimate](../../PlasmaLean/Design/CircularMovingGraphRelRetardedSphereBound.lean) under the phase and momentum bounds, without any norm of a kernel derivative. The driven field estimate still needs the convolution transfer and bounds on the other terms.

## Bound the smoothed free electric field and globalize the stopped kinetic equation

The [free electric estimate](../../PlasmaLean/Design/CircularMovingGraphMaxwellKirchhoffBound.lean) holds at every time in the chosen interval and every observation point, uniformly for all unit kernels and sufficiently large dilations. It combines the exact sheet launch with the geometric wave bound. The [fixed-device limit](../../PlasmaLean/Design/CircularMovingGraphRelCapGlobalFixed.lean) has bounded spatial support and a single continuous whole-space Maxwell field. At a threshold inside the measurement plateau the [limiting spatial law](../../PlasmaLean/Design/CircularMovingGraphRelCapGlobalRaw.lean) uses the full population in every sensor and in the cooling loss. These results still require a positive interval reached by the approximations for the kinetic limit. The magnetic and driven estimates remain.

## Construct the local weak dynamics of fixed and dilated stopped windings

For sequences reaching each earlier time below a positive limit, [the fixed-device theorem](../../PlasmaLean/Design/CircularMovingGraphRelCapDynamicsFixed.lean) and [the moving-origin theorem](../../PlasmaLean/Design/CircularMovingGraphRelCapDynamicsBlowup.lean) supply the launch, incident and current limits needed for the weak kinetic equation. The latter retains the actual field convergence for every fixed observation ball. The [finite coil field](../../PlasmaLean/Design/CircularMovingGraphRelBackgroundContinuous.lean) is continuous even in the conductors and decays at infinity. The [local Maxwell extensions](../../PlasmaLean/Design/CircularMovingGraphRelProductLimitFieldOverlap.lean) agree on overlaps. Separately, the [tested free electric field](../../PlasmaLean/Design/CircularMovingGraphMaxwellKirchhoffScale.lean) is represented by the actual dilated sheet jumps. The uniform time bound and planar comparison remain to be proved.

## Pass the stopped six-species kinetic equation to the local Maxwell limit

The [weak equation](../../PlasmaLean/Design/CircularMovingGraphRelProductLimitKineticLocal.lean) combines the local Maxwell response, the actual controlled source and the initial and terminal terms. It applies on prefixes below a positive limiting time with converging initial moments and incident field. The [angular generator](../../PlasmaLean/Design/CircularMovingGraphRelAngularLimitWeak.lean) passes to the spherical Laplacian for compact twice continuously differentiable tests including zero momentum, with nonnegative rates bounded by an inverse cube. The [Lorentz term](../../PlasmaLean/Design/CircularMovingGraphRelCapTransportWeak.lean) uses the same current and six populations on the whole observation ball. Separately, [the odd Maxwell propagator](../../PlasmaLean/Design/CircularMovingGraphMaxwellKirchhoffDual.lean) has the spherical representation in duality with graph tests. Control uniform in the momentum stop and comparison with the planar reference remain open.

## Bound the wave measure of both pressure sheets including tangential contact

The [wave estimate M7](../../PlasmaLean/Design/CircularMovingGraphRelConeWave.lean) holds at all centers on either dilated sheet up to any fixed time for sufficiently large dilation. On each chart [strong convexity](../../PlasmaLean/Design/CircularMovingGraphRelConeGeometry.lean) bounds the area of an interval of squared distances by its length times a constant, even at the closest point. A finite cover and change of variables give the uniform weighted density. Identification of the free Maxwell field with the wave integral remains. Separately, [the collision limit](../../PlasmaLean/Design/CircularMovingGraphRelProductLimitCollision.lean) uses the actual spatial operator in the pulse test identity. The [force product lemma](../../PlasmaLean/Design/CircularMovingGraphRelCapTransportProduct.lean) pairs converging fields with stopped local momentum averages at a fixed time.

## Identify the electromagnetic response of actual stopped winding pulses

The [first stop](../../PlasmaLean/Design/CircularMovingGraphRelCapStopHit.lean) uses the electric impulse envelope and preserves the initial data, smoothed Maxwell history and phase equation up to first contact or the end of the pulse. [ControlledBurn.stopped](../../PlasmaLean/Design/CircularMovingGraphRelCapStopControlled.lean) chooses common constants before the threshold and returns the full and restricted winding solutions with the physical source law. For sequences reaching every time below a positive S, [StoppedRun.dilated](../../PlasmaLean/Design/CircularMovingGraphRelCapStopDilated.lean) obtains the launch pattern, all six moment limits and the local Maxwell response on a common subsequence, without a separate assumption on current convergence. The [tested spatial gain minus loss](../../PlasmaLean/Design/CircularMovingGraphRelProductLimitSource.lean) and the [local energy loss](../../PlasmaLean/Design/CircularMovingGraphRelProductLimitSample.lean) have the corresponding limits on finite patches. A uniform lower bound on stopping times and subsequent removal of the stop remain open.

## Exhaust the stopped pulse by one subsequence for all momentum tests

The [simultaneous extraction](../../PlasmaLean/Design/CircularMovingGraphRelSpectrumWinding.lean) works on the entire open slab up to the limiting stop, for all six species and all continuous momentum tests, even if the individual times approach it from below. The [spatial source limit](../../PlasmaLean/Design/CircularMovingGraphRelProductLimitExhaust.lean) is available on finite patches with the prescribed phase and fuel bounds. The [incident field](../../PlasmaLean/Design/CircularMovingGraphRelCapTraceBackground.lean) converges locally uniformly at each limiting winding point in the clear set. Given convergence of the actual translated currents and launches, [sampled_fields](../../PlasmaLean/Design/CircularMovingGraphRelCapField.lean) proves local energy convergence of the observed field on every closed prefix before the stop. The common momentum cap and identification with the planar dynamics still require further work.

## Classify arbitrary translated launches and extract patch moments on the actual winding

The [launch limits](../../PlasmaLean/Design/CircularMovingGraphRelCapTraceCases.lean) give common subsequences on all balls for arbitrary translated centers. Every limiting pattern is homogeneous or planar, with zero launch perturbation in the escaping case. Under a fixed momentum stop, [winding moments](../../PlasmaLean/Design/CircularMovingGraphRelSpectrumPatchBudget.lean) converge for all species and continuous tests on a translated interior patch. The [physical currents](../../PlasmaLean/Design/CircularMovingGraphRelProductLimitCurrent.lean) converge pointwise almost everywhere on such patches. For varying pulse lengths, [sampled field convergence](../../PlasmaLean/Design/CircularMovingGraphMaxwellSmoothCurrentLimit.lean) follows from bounded almost everywhere current convergence on the enlarged spacetime region, including times near launch. Joint exhaustion of the patches and removal of the uniform stop remain.

## Translate the Maxwell flow and identify planar launch and sampled field limits

The [translated Maxwell group](../../PlasmaLean/Design/CircularMovingGraphMaxwellSmoothMove.lean) commutes with evolution and smoothing. [Sampled fields](../../PlasmaLean/Design/CircularMovingGraphMaxwellSmoothUniform.lean) converge strongly in local L² uniformly in time from initial convergence and strong time-integrated current convergence on enlarged balls. For converging sheet centers with converging physical offsets, [both sides of the launch](../../PlasmaLean/Design/CircularMovingGraphRelCapTraceFaces.lean) have the corresponding planar limits, giving local L² convergence of the translated magnetic and particle data. The [cell observations](../../PlasmaLean/Design/CircularMovingGraphRelProductLimitPulse.lean) use actual pulse representatives and inherit fuel ceilings. Arbitrary center sequences and complete current convergence still have to be connected.

## Construct weak limits and prove local stability of the driven Maxwell flow

Using the pinned Tau Ceti theorem on weak sequential compactness, [stopped velocity averaging](../../PlasmaLean/Design/CircularMovingGraphRelSpectrumStopped.lean) now produces a simultaneous subsequence and six measurable bounded limit densities. No candidate limit is needed as input. The [regional loss](../../PlasmaLean/Design/CircularMovingGraphRelProductLimitLoss.lean) converges with the tested reaction source under the cell hypotheses. The [local stability estimate](../../PlasmaLean/Design/CircularMovingGraphMaxwellSmoothStability.lean) gives uniform-in-time local field convergence for converging local initial data and time-integrated source errors. [Smoothing consistency](../../PlasmaLean/Design/CircularMovingGraphMaxwellSmoothError.lean) passes such errors from local finite-energy representatives to physical Maxwell currents. The kinetic sequence still needs to supply these inputs on the same patches, and the momentum stop remains.

## Join uniform local field estimates to the winding and extract all six species

The [winding theorem](../../PlasmaLean/Design/CircularMovingGraphRelCapFamily.lean) supplies bounds for the incident and stepped launch fields independent of dilation. Under a fixed momentum stop the [sampled field estimate](../../PlasmaLean/Design/CircularMovingGraphRelCapLaunch.lean) is uniform on balls of given radius, including balls meeting a pressure jump. Given weak moments and the phase box for a candidate limit, [one subsequence](../../PlasmaLean/Design/CircularMovingGraphRelSpectrumAll.lean) suffices for all species and continuous momentum tests. The [regional limit](../../PlasmaLean/Design/CircularMovingGraphRelProductLimitSpace.lean) passes the full tested local law in L² on finite patches with the stated representative hypotheses. The [Maxwell averaging limit](../../PlasmaLean/Design/CircularMovingGraphMaxwellSmoothRestrict.lean) needs strong L² convergence on just an enlarged ball. The uniform stop and the actual limiting equations are still required.

## Extract compact velocity averages from local field energy on smoothed pulses

The [pulse averaging theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpectrumCompact.lean) yields a strongly L² convergent subsequence for each localized smooth velocity test under uniform phase and source bounds and local spacetime L² control of the sampled fields. The [fixed-cap estimates](../../PlasmaLean/Design/CircularMovingGraphRelCapLocalObserve.lean) bound those fields by local initial energy, background and bounded current on enlarged balls for normalized compact kernels. The [convolution identities](../../PlasmaLean/Design/CircularMovingGraphMaxwellSmoothMatch.lean) match the translated averages with the physical observations and the Maxwell equation. A common phase-space limit and momentum control beyond a fixed stop remain to be established.

## Pass the full cell source through convergence of velocity moments

The [cell limit theorem](../../PlasmaLean/Design/CircularMovingGraphRelProductLimitLaw.lean) passes every continuous species test of the signed source and the shifted gain under convergence of the six momentum distributions on a common ball, with fixed continuous sensors and phase and fuel bounds. Vacuum cells are included. A [normalized family of even spatial smoothers](../../PlasmaLean/Design/CircularMovingGraphMaxwellSmoothUnit.lean) exists at every positive radius. Its [averages of translated Maxwell states](../../PlasmaLean/Design/CircularMovingGraphMaxwellSmoothStrong.lean) converge strongly in L² as both the radius and the L² error of the input vanish. Strong convergence of actual input fields remains a separate step.

## Remove the outer measurement cutoff for each regularized Maxwell pulse

The [unrestricted controller theorem](../../PlasmaLean/Design/CircularMovingGraphRelGateReleased.lean) fixes the initial field and particle distribution before choosing a smoothing kernel or angular step. For each kernel, the energy bound supplies a momentum radius independent of the step and of the auxiliary phase and momentum windows. The [source and energy identity](../../PlasmaLean/Design/CircularMovingGraphRelGateUncut.lean) then uses the [raw law](../../PlasmaLean/Design/CircularMovingGraphRelGateRaw.lean) on the whole momentum space. The intrinsic fast helium selection remains. The [velocity averaging equation](../../PlasmaLean/Design/CircularMovingGraphRelSpectrumPulse.lean) holds for actual measurable phase and signed source representatives. The radius involves the kernel L² norm, so the uniform momentum problem as the Maxwell smoothing shrinks is still open.

## Identify the controlled energy loss and the first weak limit identities

The [energy balance](../../PlasmaLean/Design/CircularMovingGraphRelGateBudgetSpace.lean) holds up to every time in the pulse. The integrated nonnegative withdrawal, including radiation, plus the remaining dynamical field and particle energies equals the initial energy. Rest energy is included, so the reaction and internal heat transfer cancel exactly. The [weak streaming identity](../../PlasmaLean/Design/CircularMovingGraphRelSpectrumReal.lean) moves the jumps onto separated test functions. The [signed reaction limit](../../PlasmaLean/Design/CircularMovingGraphRelProductLimitSigned.lean) passes all species against continuous tests given convergence of local moments and activation. Establishing these convergences for the actual sequence and removing the regularizations remain open.

## Run the full normalized pressure controller on the common winding

The [controlled winding theorem](../../PlasmaLean/Design/CircularMovingGraphRelGatePulse.lean) uses the same calibrated profiles as the two homogeneous solutions. With normalized launch scale one and incident multiplier 0.01, the reaction, helium transfer, radiation, heating and controlled cooling act on the actual spatial distribution. The [source law](../../PlasmaLean/Design/CircularMovingGraphRelGateLaw.lean) identifies the right hand side on each time slice. The uniform phase ceiling makes amplitude clipping inactive. The result holds for ten model time units, every positive dilation, each sufficiently large outer measurement radius, every Maxwell smoothing kernel and positive angular step. The outer window, smoothing and jumps remain. A physical ten-second conclusion still requires the unit conversion and the limit proof.

## Construct the common pressure controller with uniform source bounds

The [matched controller](../../PlasmaLean/Design/CircularMovingGraphRelGateControl.lean) uses one smooth activation for the fuel reaction, fast helium transfer and both electron resets. Radiation uses the local squared-charge ion count and electron kinetic mean. The pressure request uses the measured fast helium and the same incident reaction integrals as the daughter laws. The [reset moment identities](../../PlasmaLean/Design/CircularMovingGraphRelGateMoment.lean) include true kinetic energy. For fixed reaction and calibrated profiles, the phase growth, loss shift and gain radius are fixed before choosing the clipping ceiling or outer momentum radius. The [uniform winding theorem](../../PlasmaLean/Design/CircularMovingGraphRelMildUniform.lean) makes the reaction bounds independent of that choice too. These estimates permit the ceiling to be placed above the entire smoothed pulse. A bound for occupied momenta independent of Maxwell smoothing is still needed.

## Prove coupled pulse energy and momentum balances and the electron transfer budget

The [pulse differentiation theorem](../../PlasmaLean/Design/CircularMovingGraphRelBudgetDerivative.lean) cancels the observed electric work against the change of Maxwell energy and removes the radial contribution of angular scattering. The derivative of field plus particle energy, including rest mass, is the energy moment of the net local source. The [directional momentum balance](../../PlasmaLean/Design/CircularMovingGraphRelBudgetWork.lean) also retains the Lorentz force. The [pressure law](../../PlasmaLean/Design/CircularMovingGraphRelReactionPressureLaw.lean) applies to the activated reaction. The [electron rate identities](../../PlasmaLean/Design/CircularMovingGraphRelTransferPhysical.lean) give the exact deposited minus withdrawn power when activation confines division to the physical range. These are smoothed evolution results and conditional local identities. Construction of the common controller and the removal of the smoothing remain separate steps.

## Realize smoothed reacting pulses on every dilation of the common stellarator winding

The [joint family](../../PlasmaLean/Design/CircularMovingGraphRelMildFamily.lean) pairs the certified launch equilibrium, wall and homogeneous reference states with a self-consistent spatial approximation at every positive dilation. The [uncontrolled specialization](../../PlasmaLean/Design/CircularMovingGraphRelMildUncontrolled.lean) has full D–T activation for ten time units with no auxiliary terms. Its [source](../../PlasmaLean/Design/CircularMovingGraphRelMildPhysical.lean) is the physical pair reaction and the six jumps, including both daughter densities, with the clipping removed on the actual trajectory. [Energy and momentum](../../PlasmaLean/Design/CircularMovingGraphRelReactionConservation.lean) balance for each local collision. The [three additional reset terms](../../PlasmaLean/Design/CircularMovingGraphRelTransferIntrinsic.lean) have a common interface. Verification of the specific controller, the uniform bounds, unsmoothed limit and post-release stability remain separate.

## Prove the coil equations inside the conductors and realize the six-species reaction gain

[Weak Ampère law](../../PlasmaLean/Design/CircularMovingGraphRelBackgroundAmpere.lean) and solenoidality hold globally for the finite current. The [scaled magnetic correction](../../PlasmaLean/Design/CircularMovingGraphRelBackgroundScaled.lean) and [neutral particle launch](../../PlasmaLean/Design/CircularMovingGraphRelLaunchTori.lean) exist for every dilation. [Local source estimates](../../PlasmaLean/Design/CircularMovingGraphRelMildReaction.lean) now hold for the actual two-fuel reaction with common bounded Lipschitz activation, including charge balance and a fixed momentum reach. [The pulse theorem](../../PlasmaLean/Design/CircularMovingGraphRelMildPulse.lean) handles radial jumps simultaneously with any such admissible source. It remains to identify the combined electron and helium controls, prove bounds uniform in smoothing and pass to the spatial limit.

## Lift reaction laws to phase space and keep the fuel bound fixed under angular jumps

[Separate fuel bounds](../../PlasmaLean/Design/CircularMovingGraphRelMildFuel.lean) now follow from species preservation along flights and a gain ceiling on the selected species. [Radial scattering](../../PlasmaLean/Design/CircularMovingGraphRelMildFuelRotate.lean) preserves the bound at every positive step as well as local charge and support. The [lift of local gains](../../PlasmaLean/Design/CircularMovingGraphRelFiberSafe.lean) preserves the solver assumptions. The actual [reaction operator](../../PlasmaLean/Design/CircularMovingGraphRelReactionActivation.lean) is Lipschitz after fuel clipping and bounded Lipschitz activation. The [smoothed incident field](../../PlasmaLean/Design/CircularMovingGraphRelBackgroundFamily.lean) exists for the scaled winding. The full physical source and the unsmoothed solution remain open.

## Construct bounded positive kinetic solutions and propagate momentum and Maxwell constraints

[Bounded existence](../../PlasmaLean/Design/CircularMovingGraphRelMildEvolution.lean) clips the gain to an expanding phase box and proves the solution satisfies the original equation. It gives the electric momentum radius and finite spatial propagation. [Gauss propagation](../../PlasmaLean/Design/CircularMovingGraphRelMildGauss.lean) uses a charge conserving source, neutral launch and zero initial divergence. The same [solution belongs to L²](../../PlasmaLean/Design/CircularMovingGraphRelJumpPairFlight.lean) given compatible gains and initial data. The hypotheses on the physical reaction and control law, identification of the full source and the uniform limit remain separate.

## Construct self-consistent smoothed Maxwell and six-species kinetic solutions for local Lipschitz gains

[Coupled existence](../../PlasmaLean/Design/CircularMovingGraphRelMildFeedback.lean) now produces a simultaneous six-species mild solution and real Maxwell history with the smoothed work identity. It uses [continuity under field variation](../../PlasmaLean/Design/CircularMovingGraphRelMildJoint.lean), causal dependence and [support propagation](../../PlasmaLean/Design/CircularMovingGraphRelSpeciesSupportMild.lean). The hypotheses include a spatially local globally Lipschitz gain and a nonnegative constant loss. Charge continuity is still needed for Gauss. Separate estimates give [angular difference quotients](../../PlasmaLean/Design/CircularMovingGraphRelJumpQuotient.lean) and [integrated derivatives of product densities](../../PlasmaLean/Design/CircularMovingGraphRelDaughterVariation.lean). The physical source, uniform bounds and the limit of vanishing regularization remain open.

## Solve the prescribed field kinetic problem for a Lipschitz gain and construct the product coordinates

The [moving coordinate reduction](../../PlasmaLean/Design/CircularMovingGraphRelMildBase.lean) cancels opposite exponential weights in the Lipschitz bound. [Existence](../../PlasmaLean/Design/CircularMovingGraphRelMildPath.lean) uses Tau Ceti on the entire finite interval, with [comparison](../../PlasmaLean/Design/CircularMovingGraphRelMildCompare.lean) and [uniqueness](../../PlasmaLean/Design/CircularMovingGraphRelMildUnique.lean). The [history dependent flight](../../PlasmaLean/Design/CircularMovingGraphRelSpeciesPropagate.lean) has the required causal dependence. The two body [change of variables](../../PlasmaLean/Design/CircularMovingGraphRelDaughterChart.lean) and [gain formula](../../PlasmaLean/Design/CircularMovingGraphRelDaughterSource.lean) are justified with the full Jacobian. The global Lipschitz extension, its positive invariant bounds and the unsmoothed limit remain separate tasks.

## Bind six species transport and a capped current to the coupled local comparison

[Response](../../PlasmaLean/Design/CircularMovingGraphWaveZoneResponse.lean) deduces the joint cone estimates for a mild solution from the bounded local phase norm, a current on finite momentum measure and a Lipschitz source bound involving the observed field. The jump rate is absent from the resulting constants. The [six species current](../../PlasmaLean/Design/CircularMovingGraphRelSpeciesCurrent.lean) is a bounded linear map on integrable densities. The [weighted angular energy identity](../../PlasmaLean/Design/CircularMovingGraphRelJumpLocal.lean) allows invariant spatial and radial restrictions. Existence of the required solutions and uniform bounds remains to be proved.

## Combine relativistic Lorentz transport and angular contractions with product density estimates

The [motion estimate](../../PlasmaLean/Design/CircularMovingGraphWaveZoneLorentz.lean) now handles the actual relativistic characteristics with jumps of arbitrary rate. The [multi-species rotations](../../PlasmaLean/Design/CircularMovingGraphRelJumpSpecies.lean) fix position, conserve radial moments and act contractively. [Flight stability](../../PlasmaLean/Design/CircularMovingGraphRelFlightStability.lean) handles varying fields. The [reaction gain estimates](../../PlasmaLean/Design/CircularMovingGraphRelDaughterSquare.lean) give quantitative continuity of product densities under the stated compression hypothesis. These estimates still need to be combined with bounded distributions and an evolving self-consistent field.

## Verify the stepped Maxwell initial data and prove a rate independent estimate for mild kinetic evolution

The [initial field proof](../../PlasmaLean/Design/CircularMovingGraphMaxwellSmoothSolenoidal.lean) subtracts the maintained vacuum field from the stepped equilibrium and proves global weak solenoidality, real L² membership, the magnetic constraint and local stationarity off the interfaces. The [mild equation estimate](../../PlasmaLean/Design/CircularMovingGraphWaveZoneMild.lean) controls a local phase norm by its initial norm and integrated source, uniformly in the jump rate, for causal flights and contraction of the angular average. The [phase space cut](../../PlasmaLean/Design/CircularMovingGraphWaveZoneBall.lean) is continuous in both radius and L² data. Construction of the evolving distributions remains open.

## Control the smoothed current, verify daughter density bounds and prove Liouville for time dependent flights

A [unit mass kernel](../../PlasmaLean/Design/CircularMovingGraphWaveZoneSmoothed.lean) contracts the local L² norm at the expense of a single radius. This gives the [localized current inequality](../../PlasmaLean/Design/CircularMovingGraphWaveZoneCurrent.lean) from a phase discrepancy with bounded velocity weights on a finite cap. A [scalar comparison](../../PlasmaLean/Design/CircularMovingGraphWaveZoneJump.lean) cancels the angular jump rate exactly. Lean now proves [daughter densities](../../PlasmaLean/Design/CircularMovingGraphRelDaughterDensity.lean) with uniform bounds and [real Maxwell feedback](../../PlasmaLean/Design/CircularMovingGraphMaxwellSmoothReal.lean) under the kinetic solver assumptions. The [trace-free flight](../../PlasmaLean/Design/CircularMovingGraphRelFlight.lean) preserves volume and [acts isometrically on Lp](../../PlasmaLean/Design/CircularMovingGraphRelFlightLp.lean), using the nonautonomous variational equation in Tau Ceti.

## Prove regularized field feedback and simultaneous convergence of currents and collision observables

The [feedback theorem](../../PlasmaLean/Design/CircularMovingGraphMaxwellSmoothCoupled.lean) solves for the field history given a continuous causal kinetic current solver with uniform support and L¹ bound. The same convolution in both equations gives work balance, [Gauss propagation](../../PlasmaLean/Design/CircularMovingGraphMaxwellSmoothGradient.lean) with a continuity equation, and spatial smoothness. For localized kinetic sequences with the weak law, phase bounds and weak limit, [strong convergence of physical currents](../../PlasmaLean/Design/CircularMovingGraphVelocityAverageCurrent.lean) and [integrated product rates](../../PlasmaLean/Design/CircularMovingGraphRelLocalLimitSquare.lean) now follow. The [cone limit](../../PlasmaLean/Design/CircularMovingGraphWaveZoneTrace.lean) identifies a weak phase trace on a strict subcone under the local comparison estimates. Construction of the causal solver and uniform estimates is still required.

## Prove a cone estimate before removing the Maxwell smoothing and a causal feedback fixed point

In a ball shrinking at light speed let D be the sum of a nonnegative phase discrepancy and the local L² norm of the Maxwell perturbation. For a [stationary initial patch](../../PlasmaLean/Design/CircularMovingGraphWaveZoneFrozen.lean), a phase inequality and a current bound on balls enlarged by the smoothing radius h imply [a joint integral inequality](../../PlasmaLean/Design/CircularMovingGraphWaveZoneCoupled.lean). Each iteration costs h in radius and halves the estimate after exponential weighting. Thus [both discrepancies vanish uniformly on strict subcones](../../PlasmaLean/Design/CircularMovingGraphWaveZoneSequence.lean) as h and the phase error go to zero. This avoids assuming convergence of the fields there. Lean also proves a [causal feedback fixed point](../../PlasmaLean/Design/CircularMovingGraphMaxwellSmoothFeedback.lean) under compactness and continuity, [countable velocity compactness](../../PlasmaLean/Design/CircularMovingGraphVelocityAverageAlmost.lean) and [product gain estimates](../../PlasmaLean/Design/CircularMovingGraphRelLocalGain.lean). The kinetic solver and its estimates remain open.

## Match the six weak equations and the kinetic test to one winding and prove finite Maxwell propagation

The [joint theorem](../../PlasmaLean/Design/CircularMovingGraphRelKineticWall.lean) supplies both homogeneous solutions, the wall and winding for the common pressure pair, and the [microscopic pulse test](../../PlasmaLean/Design/CircularMovingGraphCutSITest.lean). For each common bound and all sufficiently large dilations a single observation works on any family satisfying Input.Valid with a safe plant. This includes Gauss, reaction moments and powers, and agreement with the homogeneous references and exterior vacuum beyond the wave fronts. The [Maxwell estimate](../../PlasmaLean/Design/CircularMovingGraphMaxwellGroupForcedCone.lean) controls the shrinking-ball norm for arbitrary L² data and integrable forcing. The [jump compactness theorem](../../PlasmaLean/Design/CircularMovingGraphVelocityAverageWeak.lean) and [physical kernel bounds](../../PlasmaLean/Design/CircularMovingGraphRelLocalKernel.lean) supply further ingredients. A coupled spatial solution satisfying the hypotheses remains open in Lean.

## Derive the spatial pulse hypotheses from phase locality and prove the six weak laws with time tests

The [SI reduction](../../PlasmaLean/Design/CircularMovingGraphCutSISpatial.lean) recovers all uncentered readings, profile and dispersion estimates, balances and launch counts given the capped kinetic equations, local source moments, bounded powers, a common phase and power bound, and [locality](../../PlasmaLean/Design/CircularMovingGraphCutSILocality.lean). The latter requires the two full homogeneous thermal phase laws and the release and transfer rates off the interface strips, with exterior vacuum. The [homogeneous equations](../../PlasmaLean/Design/CircularMovingGraphRelStationaryVlasov.lean) now allow time-dependent tests for six populations under one magnetic field. The [source stresses](../../PlasmaLean/Design/CircularMovingGraphRelStationaryStress.lean) cancel and the [physical kinetic energy balance](../../PlasmaLean/Design/CircularMovingGraphRelStationaryEnergy.lean) accounts for neutron energy, radiation and cooling. The spatial field and locality are open inputs.

## Extract compact velocity averages and identify measured moments from physical phase laws

The [compactness theorem](../../PlasmaLean/Design/CircularMovingGraphVelocityAverageCompact.lean) extracts a strongly convergent subsequence of the tested velocity averages under common compact support, uniform budgets and the localized streaming relation. The [four thermal populations](../../PlasmaLean/Design/CircularMovingGraphCutSIPopulation.lean) recover the reference abundance, temperature and stored energy from integrals in physical momentum coordinates. The [density bridge](../../PlasmaLean/Design/CircularMovingGraphCutSIPhase.lean) proves these identities in each spatial cell from equality of measures with the scaled homogeneous laws, and gives the exterior zero observations from a vacuum phase law. Establishing that equality off the interface strips remains a separate spatial problem.

## Prove six homogeneous species equations, Maxwell constraint propagation and localized velocity averaging

The [six species](../../PlasmaLean/Design/CircularMovingGraphRelStationarySystem.lean) obey shared incident losses, product births, transfer and controlled electron sources with exact charge cancellation. The [weak law](../../PlasmaLean/Design/CircularMovingGraphRelStationaryPrefix.lean) allows a magnetic field and inverse cube angular rate on the radial populations. The Maxwell construction now [propagates both constraints](../../PlasmaLean/Design/CircularMovingGraphMaxwellGroupDivergence.lean) under integrated continuity and proves [work balance](../../PlasmaLean/Design/CircularMovingGraphMaxwellGroupEnergy.lean) for integrable forcing. The [averaging proof](../../PlasmaLean/Design/CircularMovingGraphVelocityAverageStream.lean) upgrades weak convergence of localized phase densities to strong L² convergence of their tested averages given a plane wave streaming law and the stated bounds on its source amplitudes. The self-consistent spatial limit and its uniform estimates remain to be supplied.

## Derive the measured thermal and fuel balances in SI units from the phase equations

The [work identity](../../PlasmaLean/Design/CircularMovingGraphCutSI.lean) uses momentum in keV per light speed and kinetic energy in joules. The magnetic and angular terms vanish for energy and the electric term is precisely charge times electric field dotted with velocity. The [balance proof](../../PlasmaLean/Design/CircularMovingGraphCutSIBalance.lean) adds all four species and preserves individual fuel and electron currents. The [grid proof](../../PlasmaLean/Design/CircularMovingGraphCutSIGrid.lean) accounts for the lab to velocity correction before centering, with uniform bounds from a cap. The [source proof](../../PlasmaLean/Design/CircularMovingGraphCutSISources.lean) derives the local laws given microscopic source moments, bounded powers and initial data. Existence of the spatial kinetic system with these inputs is open.

## Construct the free Maxwell group and prove Duhamel work balance for continuous forcing

The [Fourier group](../../PlasmaLean/Design/CircularMovingGraphMaxwellGroupFree.lean) is strongly continuous and unitary on the complex six-component square-integrable fields. The [forced solution](../../PlasmaLean/Design/CircularMovingGraphMaxwellGroupDuhamel.lean) satisfies the [physical weak equation and energy identity](../../PlasmaLean/Design/CircularMovingGraphMaxwellGroup.lean) for continuous square-integrable forcing. Spatial [moment addition](../../PlasmaLean/Design/CircularMovingGraphCutKineticSum.lean) now keeps the source and current explicitly. The kinetic fixed point, constraint propagation and limiting arguments are separate.

## Match the relativistic pressure tensor and thermal comparison to the same ideal wall and winding

[The device theorem](../../PlasmaLean/Design/CircularMovingGraphRelDevice.lean) chooses the fuel and narrow electron profiles for an entire cross-section interval. It matches the tensor jump at both physical faces and the integrated pressure to the actual volumes on every scale. The same ideal vessel supplies a grid and cuts yielding a common Gauss-law observation for every tested spatial solution at sufficiently large scale. Existence of such spatial solutions and their plant data remains a separate step.

## Connect both reacting models to one spatial comparison using exact velocity moments

[The stress tensor](../../PlasmaLean/Design/CircularMovingGraphRelRadialPair.lean) has the required isotropic jump, with zero bulk charge and current for all five charged species together. [Narrower windows](../../PlasmaLean/Design/CircularMovingGraphRelSharp.lean) at 14 and 34 keV preserve the calibrated pressure and give measured thermal inventory above 38.95. This supplies the [same comparison data](../../PlasmaLean/Design/CircularMovingGraphRelReference.lean) as the original retained pulse. The [spatial proof](../../PlasmaLean/Design/CircularMovingGraphBurnRetainSpatialTransfer.lean) now uses those margins directly. All 36 affected modules, including the original comparison examples and the physical cut construction, passed a separate rebuild.

## Realize product energy and pressure by weak momentum distributions

The [finite product measures](../../PlasmaLean/Design/CircularMovingGraphRelProductMeasure.lean) with the actual boosted momenta satisfy the [integrated equation](../../PlasmaLean/Design/CircularMovingGraphRelProductWeak.lean) for every bounded measurable test. The [joint result](../../PlasmaLean/Design/CircularMovingGraphRelProduct.lean) proves radiality and energy support and identifies all their stocks on either homogeneous trajectory. The physical energy account includes preparation loss, cooling and radiation with the emitted neutrons.

## Pass six signed rotations to the angular Laplacian on momentum tests

The [Taylor estimate](../../PlasmaLean/Design/CircularMovingGraphAngleTestTaylor.lean) and [uniform convergence](../../PlasmaLean/Design/CircularMovingGraphAngleTest.lean) recover the angular Laplacian off zero. The [majorant](../../PlasmaLean/Design/CircularMovingGraphAngleTestMajorant.lean) and [weak limit](../../PlasmaLean/Design/CircularMovingGraphAngleTestWeak.lean) treat inverse-cube rates on the full ball in momentum. This assumes the stipulated weak-star convergence for densities, and supplies consistency of the angular term.

## Realize both relativistic cells with one calibration and quantify the required heat removal

[One trajectory](../../PlasmaLean/Design/CircularMovingGraphRelZone.lean) supplies the actual electron equation, integral fuel and neutron observations, physical first law and K6. [Rotational invariance](../../PlasmaLean/Design/CircularMovingGraphRelRadialTemperature.lean) makes the central fuel temperatures agree with the raw diagnostic. [Heat extraction](../../PlasmaLean/Design/CircularMovingGraphRelCooling.lean) exceeds 143.42 keV per initial electron over ten seconds. The [paired result](../../PlasmaLean/Design/CircularMovingGraphRelPair.lean) fixes one launch and three profiles for both densities and the full coefficient interval, with constant pressure difference 51269.652288 Pa. This is homogeneous and assumes the prescribed cooling model.

## Solve two-profile electron relaxation and derive physical energy and fuel balances

[Smooth radial profiles](../../PlasmaLean/Design/CircularMovingGraphRelProfile.lean) span the required pressure means. The [controller](../../PlasmaLean/Design/CircularMovingGraphRelControl.lean) has switch argument above 6.85 on the full interval, and the [electron density](../../PlasmaLean/Design/CircularMovingGraphRelRelax.lean) solves its pointwise equation with the true kinetic means. [Surviving fuels](../../PlasmaLean/Design/CircularMovingGraphRelSurviveBounds.lean) have the velocity temperature and pressure margins. The [physical ledger](../../PlasmaLean/Design/CircularMovingGraphRelLedger.lean) derives the emitted neutron power and separates the nominal event credit and the remaining mass defect. These homogeneous results require a common trajectory for their simultaneous use.

## Derive the charged pressure inventories from isotropic relativistic births

The [directional mean and pressure](../../PlasmaLean/Design/CircularMovingGraphRelLaunchPressure.lean) and [physical fluxes](../../PlasmaLean/Design/CircularMovingGraphRelFlux.lean) drive five [inventory equations](../../PlasmaLean/Design/CircularMovingGraphRelStocks.lean). With [normalized solid angle](../../PlasmaLean/Design/CircularMovingGraphRelIsotropic.lean) the same trajectory meets K3, K4 and the K5 mixture bounds for each admissible initial fuel and ash pressure moment. Calibration of these moments and the switch equation are separate steps.

## Prove ten-second homogeneous gain and all-prefix heating reserve for one relativistic kernel

The [depletion proof](../../PlasmaLean/Design/CircularMovingGraphRelHazardRate.lean) gives K3, with gain above 16.398 on the 50 keV charge and fewer than 0.0652 events per initial electron. The [launch moments](../../PlasmaLean/Design/CircularMovingGraphRelLaunchBudget.lean) give upper bounds of 90 and 350 on mean excess and its centred second moment. [K4](../../PlasmaLean/Design/CircularMovingGraphRelKernelReserve.lean) applies those bounds to every rate-three kinetic stock driven by this event law. These results concern the homogeneous fuel equations with activation one.

## Control the corrected momentum weight for inverse-cube angular scattering

The [six rotations](../../PlasmaLean/Design/CircularMovingGraphCompensatedJump.lean) and [generator estimate](../../PlasmaLean/Design/CircularMovingGraphCompensatedGenerator.lean) implement the singular angular cancellation of M23. The [comparison and integral](../../PlasmaLean/Design/CircularMovingGraphCompensated.lean) bound the gradient cost for a bounded measurable discrepancy on a finite momentum ball. These lemmas assume explicit cutoff bounds and differentiable paths. Their application to kinetic solutions remains separate.

## Construct the relativistic fast energy stock with an all-prefix deposit reserve

The [rescaling](../../PlasmaLean/Design/CircularMovingGraphRelReserve.lean) by 0.767 applies the survival estimate to the excess of relativistic alpha birth energy over 3500 keV. The [stock and power proof](../../PlasmaLean/Design/CircularMovingGraphRelReservePower.lean) constructs the rate-three energy reservoir and bounds the difference between 3500 times the event count and cumulative deposition below by 0.0111 times elapsed seconds, conditional on launch moments and hazard bounds.

## Transfer the relativistic kernel bounds to the full Gaussian pair and cut fuel launches

The [Gaussian change of variables](../../PlasmaLean/Design/CircularMovingGraphRelKernelGaussian.lean) proves all the bounds in (K2) on the six-dimensional product. With the physical incident gates and cutoffs, [the initial fuel estimate](../../PlasmaLean/Design/CircularMovingGraphRelKernelCut.lean) places the actual mean strictly between 2.549 and 2.607 and bounds the quadratic energy cost by 181. These are the inputs to the relativistic depletion calculation.

## Derive grid and energy balances from capped kinetic weak tests

The [phase law](../../PlasmaLean/Design/CircularMovingGraphCutKineticCap.lean) implies spatial balance laws for smooth momentum moments, allowing an inverse-square angular test singularity. The [four thermal species](../../PlasmaLean/Design/CircularMovingGraphCutKineticGrid.lean) supply the controlled correction and exact centered energy on the grid. The assumptions include the weak equation itself, a uniform momentum window, a phase bound and control of the forcing and sources.

## Certify all 2368 relativistic energy panels and five weighted integral bounds in Lean

A [balanced proof tree](../../PlasmaLean/Design/CircularMovingGraphRelKernelBuilder.lean) proves each integer comparison and exact total by conversion. The [certificate](../../PlasmaLean/Design/CircularMovingGraphRelKernelCertificate.lean) covers 256 through 2623 with a strictly sub-16.9 peak. The [integrals](../../PlasmaLean/Design/CircularMovingGraphRelKernelMoments.lean) establish the five scalar bounds for every calibrated temperature. Transfer from the relative coordinate to the physical incident product distribution and depletion are separate steps.

## Derive the uniform driven field and exclude late hits on the momentum cap

The [driven field comparison](../../PlasmaLean/Design/CircularMovingGraphDriven.lean) combines local cone errors, exponential tail control, a retarded kernel bound and a time inequality. The stopping theorem excludes reaching the proposed cap eventually, assuming that any persistent earlier excess yields a translated comparison of the stated kind. Extracting those charts and establishing the retarded representation for the kinetic approximations remain open steps in Lean.

## Join the spatial readout and electric probes to the stable retained-helium winding

The [joint theorem](../../PlasmaLean/Design/CircularMovingGraphCutWallFamily.lean) selects one winding, ideal wall and pair of homogeneous reference cells with a measurement test for every finite signal horizon. The [projection theorem](../../PlasmaLean/Design/CircularMovingGraphCutProjection.lean) gives a single measured history per admissible spatial state and matches its electric and flux relations. The projection uses the integrated normal electric flux divided by the distributional perimeter. It requires the kinetic inputs and weak Gauss law and makes no assertion of pointwise ambipolarity.

## Fix the physical measuring grid and recover centered energy and electric fluxes

The [wall readout](../../PlasmaLean/Design/CircularMovingGraphCutReadout.lean) fixes the cuts, protected set, signal tube and unit cubes before the input data. The [temperature and energy theorem](../../PlasmaLean/Design/CircularMovingGraphCutThermal.lean) uses one set of four species moments for all measurements. The [electric probes](../../PlasmaLean/Design/CircularMovingGraphCutGauss.lean) recover the average normal electric field as the integrated flux divided by the distributional perimeter. A spatial solution satisfying the stated weak laws and bounds is still required.

## Enclose the smooth relativistic reaction kernel on every accepted energy panel

The [pointwise bounds](../../PlasmaLean/Design/CircularMovingGraphRelKernelSandwich.lean) include both incident cutoffs. The [smoothness proof](../../PlasmaLean/Design/CircularMovingGraphRelKernelSmooth.lean) covers velocity coincidence. The [validator](../../PlasmaLean/Design/CircularMovingGraphRelKernelCheck.lean) and segment rule reduce the interval estimates to finite arithmetic. The actual total bounds and Gaussian depletion argument are separate obligations.

## Control discrepancy on backward light cones by initial and source errors

The [lateral estimate](../../PlasmaLean/Design/CircularMovingGraphLateral.lean) derives the unweighted cone bound from a scalar weak law and a strict speed cap. The [uniform statement](../../PlasmaLean/Design/CircularMovingGraphLateralWindow.lean) includes planar replacement and omitted momentum terms and gives the convergence of (M27) for almost every vertex, under the stated uniform error bounds. The derivation of these errors from the kinetic approximation remains open in Lean.

## Construct a passing pulse history from local balances on the measured cuts

The [performance theorem](../../PlasmaLean/Design/CircularMovingGraphCutMeasured.lean) constructs the pulse history using the weak time laws, signed rates, raw moments and a controlled velocity correction. It proves the monitored bounds on cuts carrying the geometric transfer theorem. A [fixed unit grid](../../PlasmaLean/Design/CircularMovingGraphCutGrid.lean) supplies regular cells. The proof still requires a kinetic realization, the relation to the electric diagnostic and the plant assumptions.

## Derive the signed correction rate on clipped cubes even through vacuum

The [vacuum estimate](../../PlasmaLean/Design/CircularMovingGraphCutCube.lean) weights the change of the mean by the clipped particle count. Weak laws for counts and scaled first moments imply Lipschitz time dependence of the directed correction, including at zero density. The [finite sum](../../PlasmaLean/Design/CircularMovingGraphCutCubeSum.lean) gives an additive energy measurement and an exact signed drift for all time prefixes with a separate dispersion term. Four thermal species give a density bound independent of the number of cubes.

## Construct the complete measured pulse history from weak spatial signals

The [record theorem](../../PlasmaLean/Design/CircularMovingGraphCutRecord.lean) supplies all history fields, every positive cut meter, annular readout and spatial ledger from time-integrable signals, exact local weak laws, enclosed species currents and the supplied correction and plant data. It preserves a chosen scalar electric observation. The history is now a conclusion. Relating all signals to one kinetic solution is the remaining physical step.

## Derive both phase estimates for spherical Maxwell comparison from weak tests

The [weighted phase proof](../../PlasmaLean/Design/CircularMovingGraphConePhase.lean) derives both estimates (M24) from nonnegative compact tangent tests and a bound on the local variation source. The dyadic factor enters only the source. The exponential constant is uniform in the momentum cutoff. The raw kinetic test inequalities and the retarded representation remain to be derived in Lean.

## Prove relativistic event kinematics and the lab density Jacobian bound

The [collision proof](../../PlasmaLean/Design/CircularMovingGraphRelCollisionLab.lean) verifies positive mass shells and conservation with the nominal masses. Incident energy, flux, both daughter windows and the affine excess estimate use the accepted gates. The [Jacobian proof](../../PlasmaLean/Design/CircularMovingGraphRelCollisionJacobian.lean) gives smooth incoming coordinates, injectivity and an absolute determinant lower bound for the outgoing maps. The angular mean assumes zero first moment. Reaction operator estimates and integration against solutions remain distinct steps.

## Assemble the spatial ledger from weak laws, calibrated profiles and sealed support

The [laboratory meter](../../PlasmaLean/Design/CircularMovingGraphCutLedger.lean) combines weak laws for energy and species, signed flux measurements, exact launch densities and plant bounds. The [outer seal](../../PlasmaLean/Design/CircularMovingGraphCutLedgerSeal.lean) follows from current support and continuity of the measured outer rate. The lab correction and measured channel identities remain explicit inputs.

## Transfer the ten-second test from measured densities on a dilated wall device

The [wall theorem](../../PlasmaLean/Design/CircularMovingGraphCutInventoryTransfer.lean) chooses one protected region and observation cuts for every sufficiently large scale with a common [tube](../../PlasmaLean/Design/CircularMovingGraphCutTube.lean) around both sheets. The [integral readout](../../PlasmaLean/Design/CircularMovingGraphCutInventoryReadout.lean) yields the required heat, population and power margins for the N-469 cells. Together with the annular estimates and the exact spatial ledger these imply FinitePulsePerformance. Constructing the kinetic densities, balances and plant remains necessary.

## Derive almost everywhere coincidence through the transverse Maxwell integral

The [spherical theorem](../../PlasmaLean/Design/CircularMovingGraphTransverse.lean) reduces the angular comparison to the verified logarithmic inequality using measurable essential suprema and weighted Fubini. It proves almost everywhere vanishing for all the discrepancies under wedge support, the phase and field inequalities, momentum control and the spherical estimate of N-471. Deriving these inequalities from solutions of the partial differential equations remains open in Lean.

## Recover measured densities and centered temperatures uniformly from bounded profiles

The [annular readout](../../PlasmaLean/Design/CircularMovingGraphCutProfileReadout.lean) includes the subtraction of the squared mean velocity. The [uniform theorem](../../PlasmaLean/Design/CircularMovingGraphCutProfileLimit.lean) proves all three profile bounds at large dilation from bounded raw moment densities matching the homogeneous regions outside a measurable set of volume at most a constant times L². The error includes the empty collar. The kinetic realization of the supplied densities remains a separate input.

## Select the same finite winding for the relativistic stocks and the ideal wall

The [relativistic selection](../../PlasmaLean/Design/CircularMovingGraphRelWall.lean) chooses the fixed-wall device for 512696.52288 and 461426.870592 Pa. For every pair of admissible homogeneous pressure stocks it gives both jump identities on the same traces. The result does not assert that such stocks solve the spatial evolution after the sheets are released.

## Distinguish exact event counts from physical release and bound the relativistic measurements

The [event ledger](../../PlasmaLean/Design/CircularMovingGraphRelEventLedger.lean) distinguishes exact counts from signed laboratory energy and bounds the resulting gain. The [thermal measurements](../../PlasmaLean/Design/CircularMovingGraphRelThermalMixture.lean) recover strict physical velocity and pressure margins under moment bounds. The calibration does not supply a kinetic solution or the collision integral estimates.

## Close the singular Maxwell comparison by a single logarithmic estimate

In [N-471 §7](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/notes/theory/circular-maxwell-continuation.md) the singular angular contribution and the cone kernel have different radial powers. The [comparison proof](../../PlasmaLean/Design/CircularMovingGraphCone.lean) uses the averaged inequalities, dyadic momentum cutoffs and a short-interval Grönwall argument to make the integrated field, phase and singular errors vanish almost everywhere. The [comparison hypotheses](../../PlasmaLean/Design/CircularMovingGraphConeComparison.lean) include the weighted kinetic bounds and the transversely integrated retarded estimate. The derivation from the kinetic equations is still informal.

## Recover the signed rate through every cut from one weak conservation law

Assume bounded densities, sources and measurable currents with one [weak balance](../../PlasmaLean/Design/CircularMovingGraphCutFluxRate.lean) on smooth compact spatial tests. [Inner tests](../../PlasmaLean/Design/CircularMovingGraphCutFlux.lean) approximate the open cuts with an integrated gradient bound. The cumulative export is Lipschitz, with [a signed rate](../../PlasmaLean/Design/CircularMovingGraphCutFluxTrace.lean) whose integral equals the limiting net outward flux on every time interval. In particular a spatial pointwise normal trace is unnecessary. Establishing the weak laws from a kinetic solution remains a separate step.

## Prove the planar driven Maxwell bound from positive weak energy flux

The [planar field estimate](../../PlasmaLean/Design/CircularMovingGraphPlanar.lean) of [N-471 §3](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/notes/theory/circular-maxwell-continuation.md) follows from the stated energy and current budgets, transport of the two transverse modes, and the longitudinal Gauss and mean relations. Testing against averaged backward triangles avoids choosing traces on individual null lines. The upper bound uses initial energy, source power and charge inventories, with no prescribed momentum cutoff in the constant. The construction of a kinetic solution satisfying these hypotheses remains informal.

## Construct all observation cuts with the occupied volumes and a buffered core

The [actual winding](../../PlasmaLean/Design/CircularMovingGraphCutWall.lean) admits an exact nested family at every sufficiently large dilation. Its pressure faces occur at their measured volume fractions. The outer observation region fits inside the fixed wall and between collars of thickness comparable to L to the two thirds. [Annuli](../../PlasmaLean/Design/CircularMovingGraphCutResolution.lean) have the specified minimum volume, core and edge containment, and an initially empty fraction at most L to the minus one twelfth. The open cuts have a linear bound on the volume of their boundary layers. They may be disconnected. The original smooth harmonic cuts remain a separate choice for the informal transport calculation.

## Transfer the retained-helium burn margins to measured histories on every cut

The [spatial transfer](../../PlasmaLean/Design/CircularMovingGraphBurnRetainSpatialTransfer.lean) uses the occupied electron count for the power estimates and the full design counts for the labelled inventories. Exact [signed cut balances](../../PlasmaLean/Design/CircularMovingGraphBurnRetainSpatialLedger.lean) and explicit one-sided errors imply all prefix budgets, a positive alpha reserve for positive times and absorbed gain above 16.33. The family result allows an absolute power error of order L to the five halves and uniformly vanishing errors in the other diagnostics. A zero-collar reference checks consistency. The kinetic solution, its measurement estimates, helium retention and plant safety still require independent proofs.

## Scale the conducting-wall energy and the measured plasma volumes together

The [scaling lemmas](../../PlasmaLean/Design/CircularMovingGraphWallScaleBurn.lean) apply to the two conclusions on one winding from the preceding variations theorem. For every positive dilation the physical quadratic energy scales like volume, beta is unchanged, and [all compatible velocities](../../PlasmaLean/Design/CircularMovingGraphWallScaleStable.lean) satisfy the bound. Covariant flux scales with area and the height mass with the fourth power of length. The enlarged homogeneous comparison has the same volume fraction, with pressure integral and launch counts measured on the actual dilated regions. This result does not supply a spatial kinetic solution.

## Realize every compatible pair of plasma velocities by a physical energy path

The [same corrected winding](../../PlasmaLean/Design/CircularMovingGraphWallVariationFamily.lean) has positive volume beta, the two-sided weak energy dynamics, and a [moving energy path](../../PlasmaLean/Design/CircularMovingGraphWallPhysicalPath.lean) for each pair of ambient C² displacements with common inner normal. A [boundary-preserving flow](../../PlasmaLean/Design/CircularMovingGraphWallDrift.lean) followed by a common motion lets the tangential velocities differ. Conservation of mass and magnetic pairing removes the need for second derivatives of the initial field. The twice-normalized energy difference converges to the nonnegative form for every adiabatic exponent greater than one. The retained specialization includes the homogeneous ten-second cells. It makes no nonlinear stability or spatial transport claim.

## Identify the physical second coefficient for common motions and the energy isometry

[The common motion theorem](../../PlasmaLean/Design/CircularMovingGraphWallCommon.lean) identifies twice the quadratic energy increment divided by the squared parameter with the ideal form in the limit. The plasma fields move by flux freezing, and [the moving vacuum shell](../../PlasmaLean/Design/CircularMovingGraphWallMinimum.lean) uses its strict energy minimum. The derivation applies to compactly supported C² velocities inside the wall and adiabatic index greater than one. The [general assembly](../../PlasmaLean/Design/CircularMovingGraphWallAssemble.lean) admits separate plasma velocities subject to regional expansions. [The completed physical energy action](../../PlasmaLean/Design/CircularMovingGraphWallEvolutionIsometry.lean) is a strongly continuous group of surjective linear isometries after quotienting out the neutral directions.

## Compute the two variations and pressure-face terms without second field derivatives

[Volume and surface Gauss identities](../../PlasmaLean/Design/CircularMovingGraphWallSide.lean) hold for the three corrected fields with only one continuous derivative on each side. The proof smooths the scalar contraction with the velocity, avoiding a closed continuation through the sheet. [The interface identities](../../PlasmaLean/Design/CircularMovingGraphWallJump.lean) give zero combined linear stress and precisely the two normal pressure-gradient terms. The [material expansion](../../PlasmaLean/Design/CircularMovingGraphWallTaylor.lean) and [nonlinear vacuum minimum](../../PlasmaLean/Design/CircularMovingGraphWallTaylorMinimum.lean) compute the second coefficients before assembly. A single common motion and independent tangential slides must still be linked to the full energy.

## Construct the two-sided linear energy evolution for the fixed-wall winding

[The retained winding](../../PlasmaLean/Design/CircularMovingGraphWallEvolutionFamily.lean) supports a strongly continuous group for every positive choice of the two constant mass densities and adiabatic exponent. [The weak equation](../../PlasmaLean/Design/CircularMovingGraphWallEvolutionPhysical.lean) gives conserved energy and uniform bounds on velocity, the three magnetic fields, two weighted divergences and both normal heights. The displacement itself can have neutral directions. This proves linear stability for the specified form. Its derivation from path energy and stability of the evolving kinetic plasma are distinct questions.

## Prove positive plasma beta and the exact vacuum energy decrement

[Both plasma integrals](../../PlasmaLean/Design/CircularMovingGraphWallBeta.lean) are finite and strictly positive. Their ratio is unchanged by every positive dilation. This is a pointwise result on the selected family without a uniform lower bound across windings. [The vacuum energy correction](../../PlasmaLean/Design/CircularMovingGraphWallDefectMotion.lean) on this wall subtracts the invisible part of the frozen variation at second order, leaving precisely the least-energy response. [The field defect on the moved shell](../../PlasmaLean/Design/CircularMovingGraphWallDefect.lean) gives the same norm relative to the given C¹ extension. The full second variation still needs the two plasma contributions and their interface cancellation.

## Differentiate the weighted vacuum minimizer and close the physical strain graph

[The vacuum formula](../../PlasmaLean/Design/CircularMovingGraphWallWeight.lean) uses the Piola metric on the fixed shell. It gives the unique minimizer at small parameter and the Eulerian rate after the first-order transport correction. [Graph closability](../../PlasmaLean/Design/CircularMovingGraphWallCloseStrain.lean) holds on WallData. For displacements tending to zero in mass and strongly converging volume strains, both frozen fields, both divergences and the responding vacuum have zero limit. Both half-order costs and the quadratic form then tend to zero. The complete evolution, identification with path energy and spatial application are separate.

## Prove all-mode positivity for a conducting wall on the retained winding

[The fixed-wall theorem](../../PlasmaLean/Design/CircularMovingGraphWallFamily.lean) gives a family for any two ordered positive pressures. Its retained-helium specialization uses the same current tubes and tori. For every pair of ambient C¹ plasma displacements with matching normal components there is a unique L² least-energy vacuum response with the prescribed closed-test moments. The [quadratic form](../../PlasmaLean/Design/CircularMovingGraphWallIdeal.lean) controls both heights, half the total magnetic energy and the full weighted compression for every nonnegative adiabatic index. No Fourier modes are excluded. This proves the energy bound of [N-470](circular-fixed-wall-performance.md) for the stated form. Identification with the path second derivative, evolution and the spatial reacting pulse require separate arguments.

## Select the corrected winding with the conducting wall and both height bounds

[The moving wall estimate](../../PlasmaLean/Design/CircularMovingGraphWallSelect.lean) uses a stationary wall around the reference plasma with arbitrarily small positive reference gap, disjoint from the winding. Joint trace estimates control all four transformed fields and the normal derivative jumps. The same corrected winding realizes the retained homogeneous pulse and the lower bounds of [N-470](circular-fixed-wall-performance.md) for arbitrary regular heights and magnetic energy satisfying the three closed-form tests. The tests still need to be supplied by the physical perturbations. The free-exterior sign and spatial evolution remain separate.

## Control both reference heights and test tangential perturbations by closed forms

[The physical weighted estimate](../../PlasmaLean/Design/CircularWallLoadSurface.lean) and [the two-gap estimate](../../PlasmaLean/Design/CircularWallLoadGap.lean) apply to independent continuous heights under closed-test bounds. The gap condition can be imposed during selection of the reference stack. [Fourier lifting and Stokes](../../PlasmaLean/Design/CircularMovingGraphWallWork.lean) test arbitrary first-order small trace errors at a cost bounded by their squared size times the half-order height cost. [The common lift](../../PlasmaLean/Design/CircularMovingGraphWallPullMotion.lean) fixes a closed set away from both faces and controls Piola distortion. A second rebuild of the 561 dependent modules of the generalized Fourier lift also passed.

## Verify the retained helium reference pulse on the corrected winding

The [two-layer performance theorem](../../PlasmaLean/Design/CircularMovingGraphBurnRetainPerformance.lean) now uses a single calibrated launch, positive electron mixtures, full helium retention and zero auxiliary power for ten seconds. The target absorbed gain is 16.34. The actual pressure jumps and volumes agree on a single winding. [Cooling beyond radiation](../../PlasmaLean/Design/CircularMovingGraphBurnRetainCooling.lean) must exceed 143.45 keV per initial electron. External material limits remain hypotheses and this proof concerns the homogeneous comparison.

## Keep the annular gap and trace accuracy through the joint winding theorem

[Return selection](../../PlasmaLean/Design/CircularMovingBaseJumpStack.lean) now places the second face in any given open neighbourhood of the first. [The reference criterion](../../PlasmaLean/Design/CircularMovingGraphReferenceExistence.lean) and [trace criterion](../../PlasmaLean/Design/CircularMovingGraphBurnJointFamily.lean) keep such a restriction and any subsequent open condition on both graphs and all four traces through the joint weak equilibrium and nominal pulse. This verifies the order of choices in N-470. The actual stability inequality is separate.

## Prove the launch hazard and alpha deposition bound for the nominal reaction law

The [radial kernel](../../PlasmaLean/Design/CircularMovingGraphBurnBoschSmooth.lean) is smooth and compactly supported. [Conditional moments](../../PlasmaLean/Design/CircularMovingGraphBurnCorrelationAccepted.lean) and the [daughter spread](../../PlasmaLean/Design/CircularMovingGraphBurnSpreadNominal.lean) now discharge both Gaussian inputs of N-469. For any calibrated temperature in the window, the cumulative bound follows from fuel depletion and the initially empty fast energy equation. This step needs no assumed hazard or correlation bound. Realization of the retained-helium reservoirs and the spatial dynamics are separate.

## Derive the radial fourth order Gaussian correlation estimate

[Rotation and conditional averaging](../../PlasmaLean/Design/CircularMovingGraphBurnCorrelationSquare.lean) give the squaring inequality. [The quadratic projection](../../PlasmaLean/Design/CircularMovingGraphBurnCorrelationProject.lean) uses variance one half in each coordinate. [Radial Taylor cancellation](../../PlasmaLean/Design/CircularMovingGraphBurnTaylorSphere.lean) proves the small-parameter fourth order bound for the orthogonal remainder. These results address the contraction in N-469 §2. Substitution of the actual cut launch laws and verification of the resulting second moments are separate steps.

## Check the cumulative alpha budget from selective depletion and fast storage

The [alpha availability theorem](../../PlasmaLean/Design/CircularMovingGraphBurnHazardDeposit.lean) gives a margin of at least 0.00074 times elapsed seconds in keV per initial electron on every prefix through ten seconds. It uses full transfer at four per second, the actual depleted rate, the sharp initial hazard bound, the daughter mean and variance estimates, and the fast reservoir equation. The checked comparison is conditional on these inputs. It credits no escape or direct extraction.

## Bound the relative energy of accepted events and prove log convexity of the burn rate

The [signed panel proof](../../PlasmaLean/Design/CircularMovingGraphBurnBoschEvent.lean) gives a rate-weighted relative energy strictly below 48.5 keV for the Maxwellian pair with the relative gate alone. It uses both sides of the original 1312 interval enclosures. For velocity-selective depletion [the comparison theorem](../../PlasmaLean/Design/CircularMovingGraphBurnHazardComparison.lean) proves logarithmic convexity of the event rate by supporting exponentials. The [improved initial decay bound](../../PlasmaLean/Design/CircularMovingGraphBurnHazardLaunch.lean) still requires an inequality on the two conditional second moments.

## Keep the magnetic surfaces and measured pulse in one equilibrium theorem

[The joint theorem](../../PlasmaLean/Design/CircularMovingGraphBurnJoint.lean) retains the actual pressure equations alongside the moved domains, both protected tori, linear evolution, finite stability reduction and spatial dilation. The pressure and kinetic reference histories concern the same volumes and field traces. Two homogeneous layers meet the operating specification with supplied plant safety. This proves neither the sign of the finite stability form nor a spatial kinetic existence theorem.

## Transfer the operating limits to spatial histories with signed flux and uniform errors

[The spatial transfer theorem](../../PlasmaLean/Design/CircularMovingGraphBurnSpatialTransfer.lean) proves performance from two nominal cells, signed balances, physical input integrals and explicit one-sided errors on a new history. The [ledger proofs](../../PlasmaLean/Design/CircularMovingGraphBurnSpatialLedger.lean) handle nonzero transport, electric work, directed energy and every fast-particle prefix. The estimates and measured balances for solutions of the kinetic equations remain separate analytical obligations.

## Match the homogeneous pulse to the measured volumes and pressure jumps of a finite winding

[The common coil theorem](../../PlasmaLean/Design/CircularMovingGraphBurnCoil.lean) supplies positive winding thickness, the weak equilibrium, both physical pressure jumps at the two nominal densities, the initial 15 keV temperatures and the pressure integral on the actual core and shell. Two calibrated homogeneous histories meet the ten-second specification for every plant satisfying its wall bounds. The theorem retains the spatial dilation law for the equilibrium. It makes no spatial transport or engineering claim.

## Check the two homogeneous layers against the ten-second operating specification

[Burn.Operating.homogeneous_performance](../../PlasmaLean/Design/CircularMovingGraphBurnContractPulse.lean) constructs both nominal kinetics at fixed density levels and satisfies FinitePulsePerformance on their homogeneous history for every positive two-layer volume split, conditional on the specified external wall envelopes. It includes the thermal ash in storage, leaves the fast inventory out of thermal energy, tests pointwise floors only through half the core volume, and counts zero electrical output. It prescribes cooling and exhaust and does not identify this history with a spatial solution.

## Prove a concrete controlled ten-second burn from the accepted microscopic law

[Bosch.pulse](../../PlasmaLean/Design/CircularMovingGraphBurnBoschPulse.lean) combines the physical speed, accepted channel, calibrated launches, two-body identities and scalar evolution to prove performance with no supplied numerical moments or solution. [Bosch.nominal](../../PlasmaLean/Design/CircularMovingGraphBurnBoschNominal.lean) fixes the nominal masses, smooth acceptances, density and ten-second pulse and includes an electron distribution realizing the controller. The model prescribes extraction, rates and costs. It proves no electrical output or spatial confinement.

## Certify all 1312 reaction panels and the daughter and electron energy identities

[Bosch.scalar_sums](../../PlasmaLean/Design/CircularMovingGraphBurnBoschSums.lean) proves all four panel sum bounds from 1312 integer witnesses. The builder proposes endpoints and the kernel checks each comparison and join. The [certificate module](../../PlasmaLean/Design/CircularMovingGraphBurnBoschCertificate.lean) took 3.20 s, 3224600 KiB peak RSS and 2.2 MiB private olean on a local run. [BirthMass.launch](../../PlasmaLean/Design/CircularMovingGraphBurnBirthLaunch.lean) supplies the launch with conserved momentum and energy in every accepted direction and the fast transfer band. [Cell.electrons](../../PlasmaLean/Design/CircularMovingGraphBurnElectron.lean) constructs a positive mixture given three profiles. The connection from these ingredients to a single pulse is the next step.

## Construct the homogeneous burn from static data and enclose thermal weights

[Burn.exists_cell](../../PlasmaLean/Design/CircularMovingGraphBurnEvolution.lean) supplies the two survivor profiles, scalar product reservoirs and burn ledger from the measurable launch, kernel and daughter data with their static bounds. It proves rate continuity and integrability. The thermal controller is part of this model. [Bosch.weight_sq_bounds](../../PlasmaLean/Design/CircularMovingGraphBurnBoschWeights.lean) encloses the Maxwellian weights on a physical energy grid with integer exponential bounds. The microscopic panel checks, kinetic realization of the thermal mixtures and spatial evolution are separate.

## Construct both velocity-selective fuel populations on the full pulse

[Burn.exists_depletion](../../PlasmaLean/Design/CircularMovingGraphBurnFuel.lean) constructs both survivor profiles on arbitrary probability spaces for a measurable bounded kernel satisfying the stated rate hypotheses. A global Tau Ceti ODE theorem applies to bounded measurable optical depths. Their monotonicity removes the auxiliary clamp for positive time. This supplies the fuel part of the homogeneous trajectory. The product energies, controller and rate enclosures are separate.

## From panel enclosures to the two actual fuel laws

[Bath.Burn.panel_launch](../../PlasmaLean/Design/CircularMovingGraphBurnPanelLaunch.lean) rescales Gaussian velocities and transfers the three moments to the accepted channel for two independent calibrated fuel laws. It includes both the normalization of each cut Gaussian and the two additional factors in the kernel. The cross-section ceilings, panel inequalities and four finite sums remain inputs.

## Thermal calibration of a smooth compact fuel launch

[Bath.Burn.window_launch](../../PlasmaLean/Design/CircularMovingGraphBurnCalibrateSmooth.lean) constructs the 22.5 keV mean from a smooth filter at temperature between 15 and 15.01 keV. It uses proved mass and energy tails, continuity and a second moment calculation. [Bath.Burn.panel_moments](../../PlasmaLean/Design/CircularMovingGraphBurnPanel.lean) derives the Gaussian integral enclosures from pointwise bounds on a finite partition in relative energy. Certification of the particular cross section and panel sums remains separate.

## Gaussian pair reduction and truncation for the accepted D–T channel

[Bath.Burn.kernel_moments](../../PlasmaLean/Design/CircularMovingGraphBurnGaussianMoments.lean) reduces the mean, square and incident-energy cost to one-dimensional expectations with the Gamma law. Independence of centre and relative velocity supplies the extra 3T/2 in the last integral. [Burn.Cutoff.moments](../../PlasmaLean/Design/CircularMovingGraphBurnTruncate.lean) transfers bounds through launch normalization and additional incident cutoffs with loss of at most one part in 100000 in each launch mass. The numerical panel inequalities, the connection to the microscopic channel and the solution of the kinetic equations remain separate.

## High-speed kinetic tensors, density and work estimates

[Bath.Serre.tensor_lower](../../PlasmaLean/Design/CircularMovingGraphSerreTensor.lean) controls the determinant of the four-dimensional kinetic tensor from a phase density cap and a finite second moment. [Bath.Tail.phase](../../PlasmaLean/Design/CircularMovingGraphTailNormIntegrated.lean) proves the spatial density, absolute current and high-speed tail inequalities. [Reaction.work_holder](../../PlasmaLean/Design/CircularMovingGraphWorkHolder.lean) gives the field-current estimate. [Reaction.short_negligible](../../PlasmaLean/Design/CircularMovingGraphWorkShort.lean) verifies the last power comparison for angular pulses with exponent below 1/15 given the derived upper bound. Serre compensated integrability and the kinetic and elliptic arguments that supply these bounds remain informal.

## Depletion, temperature and gain on one homogeneous reaction trajectory

Given launch moment bounds, a nonnegative solution of the velocity-selected two-fuel equations and the stated transfer and exhaust equations, [Burn.Cell.performance](../../PlasmaLean/Design/CircularMovingGraphBurnPerformance.lean) proves pressure matching and both fuel temperatures from the actual surviving populations. On 9.75 to 10 seconds it proves fusion energy above 13.08 times the absorbed startup-plus-auxiliary input and conservative alpha deposition above 2.33 times this input. These are model ratios. Microscopic integrals, existence and the realizability of the required local heat sinks are separate. [Reaction.coupled_compare](../../PlasmaLean/Design/CircularMovingGraphReactionCompare.lean) and its companion results derive fixed-duration estimates from the inequalities of N-461 via the Tau Ceti integral Gronwall theorem.

## Local velocity convergence implies centered thermal and density floors

Under the bounded-density and finite-moment hypotheses of N-460, [Bath.angular_floor_limit](../../PlasmaLean/Design/CircularMovingGraphGasFloorLimit.lean) takes local weighted velocity convergence on each fixed ball and proves the density and centered temperature lower bounds at every time and almost every core point. It handles all trial mean velocities on a common set and requires no assumption of an upper bound on the tails uniform in size. The reverse-flight estimates supplying the local convergence remain informal.

## Neutral D–T and electron launch on the pressure-bearing coil family

[GraphMetric.coil_dt_mesh](../../PlasmaLean/Design/CircularMovingGraphGasLaunchCoil.lean) takes a common positive temperature and positive masses. Fractions one quarter, one quarter and one half give zero launch charge in every mode and the exact isotropic pressure tensor pointwise on the two cells, including the pressure jump convention. The same initial distribution works for every magnetic smoothing index, angular law and step size with exact prefix accounting. [Bath.pressure_launch](../../PlasmaLean/Design/CircularMovingGraphGasLaunchPressure.lean) works for a bounded measurable nonnegative pressure on any open finite-volume region. There is no reaction term or passage to the time continuum in these declarations.

## Exact angular iteration and integrated modal response

[MeshDomain.pitch](../../PlasmaLean/Design/CircularMovingGraphGasPitch.lean) gives equality between the initial free energy and the sum of the surviving free energy, signed wall integrals and nonnegative angular losses for every mesh prefix, with a measurable speed law for each species. The polar integral argument proves conservation of mass and the electric coefficients by each update. [Bath.ModalWork.integrated](../../PlasmaLean/Design/CircularMovingGraphModalWork.lean) uses the Tau Ceti absolutely continuous chain rule for an integrated response estimate. The Gram law, coercivity under perturbation and continuity argument in Bath.work_bootstrap complete the abstract estimate. The continuous kinetic moment equations and their uniform bounds remain informal.

## A common kinetic mesh on the finite-coil domains

For the actual [two pressure domains](../../PlasmaLean/Design/CircularMovingGraphCoilMesh.lean), a compactly supported field agrees exactly with the magnetic field in the inner domain. On the outer domain a sequence of uniformly bounded smooth fields converges in L¹ to the piecewise magnetic field. The approximants are used for transport only. Every mesh has a [common voltage evolution](../../PlasmaLean/Design/CircularMovingGraphGasMesh.lean) with mass and free energy accounting for all prefixes under the stated velocity update hypotheses. A separate [signed flux theorem](../../PlasmaLean/Design/CircularMovingGraphCellFluxEnergy.lean) controls the integrated total energy transfer under the supplied local balance and moment bounds of N-459. The full continuum argument remains informal.

## An exact entropy identity for the common absorbing flight

For any finite mixture at a common positive reference temperature, [entropy_step](../../PlasmaLean/Design/CircularMovingGraphEntropyStep.lean) constructs a midpoint voltage from the actual transported densities. The absorbed particles contribute the outgoing integral with the area and normal speed in the chart. The free energy, including the quadratic modal field term, is conserved after addition of this wall integral. The reference constants are subtracted on both sides. Integrable initial mass and free energy, smooth bounded field data and the geometric wall hypotheses are required. This proves the transport identity in N-459 before the velocity update. It does not pass to the time-continuous limit.

## Corrected toroidal walls and explicit loss bounds for pressure cells

Both pressure interfaces of the [finite-coil construction](../../PlasmaLean/Design/CircularMovingGraphCoilWallExists.lean) supply the parametrization, orientation and grazing hypotheses of the kinetic theorems. This statement concerns the geometry of the displaced surfaces. The [cell estimate](../../PlasmaLean/Design/CircularMovingGraphCellEstimateClose.lean) proves explicit joint bounds for the normalized losses, cell changes, selected first exits and entropy under supplied transport, dissipation and strip inequalities. The [time scaling](../../PlasmaLean/Design/CircularMovingGraphCellEstimatePulse.lean) gives decay for the subcritical powers of size in N-459. The full kinetic construction at the magnetic jumps is still informal.

## The first-exit Jacobian and entropy for selected populations

The [wall theorem](../../PlasmaLean/Design/CircularMovingGraphExitChartFlux.lean) integrates any nonnegative launch weight over exactly the lost initial points. It uses one differentiable chart with a measurable fundamental domain and outward orientation. The inverse flow Jacobian gives area times outward normal speed, including zero at tangencies. For an internal population the [two auxiliary densities](../../PlasmaLean/Design/CircularMovingGraphTagBinary.lean) control the entropy cost of erasing its label at first contact. The [integrated inequalities](../../PlasmaLean/Design/CircularMovingGraphTagLedger.lean) give the endpoint cancellation under the transport and collision estimates. The complete compactness limits and internal loss theorem of N-459 remain informal.

## Angular entropy loss for the six-rotation update

The [spherical estimate](../../PlasmaLean/Design/CircularMovingGraphAngularSphere.lean) uses the actual solid-angle measure on the unit sphere in three dimensions. Six signed rotations preserve speed, contract the angular mean by (1 + 2 cos b)/3 and give an entropy drop controlling the squared current on a shell of positive mass. The proof assumes a nonnegative integrable density with integrable entropy. The [time-step coefficient](../../PlasmaLean/Design/CircularMovingGraphAngularStep.lean) converges to twice the scattering frequency at fixed speed. This supplies the shell estimate. Integrating over the speed variable and taking the kinetic limit remain open in Lean.

## A complete volume-preserving family for grounded absorbing flights

The [grounded flight](../../PlasmaLean/Design/CircularMovingGraphGroundedFlight.lean) constructs the trajectories and common voltage directly from a bounded C¹ magnetic field, C² grounded voltage modes with bounded derivatives, an open vessel with a parametrized wall and appropriate initial measures. The full phase flow preserves product volume. The kinetic and electric energy identity stops each particle at the first boundary hit or the end of the step. One extended autonomous flow gives simultaneous voltage dependence and a second time rescaling proves joint differentiability. [Volume preservation](../../PlasmaLean/Design/CircularMovingGraphHaarFlow.lean) holds for all times on finite-dimensional real normed spaces under the zero trace condition. The outgoing wall density and the two compactness limits are still separate obligations.

## Grazing contacts and a countable mixture of species

For a [parametrized wall](../../PlasmaLean/Design/CircularMovingGraphGrazing.lean) with a smooth tangent parametrization, every interior tangency pulls back to a five-dimensional image in six-dimensional phase space and hence to a null set. The [multispecies voltage theorem](../../PlasmaLean/Design/CircularMovingGraphFlightStep.lean) applies the result to a countable mixture with absolutely continuous phase marginal. Joint continuity, a differentiable backwards flow and the Lorentz equations now suffice for the regularity and measurability assumptions of the energy step. This does not yet construct that flow or identify a first-exit density.

## A self-consistent voltage step with absorption

The [modal step](../../PlasmaLean/Design/CircularMovingGraphModalStep.lean) treats a measure of particles of varying masses and signed charges. In a Dirichlet-orthonormal basis a continuous bounded terminal charge response has a midpoint fixed point by Tau Ceti Brouwer. We prove continuity by dominated convergence through absorption, permitting voltage-dependent null sets of exceptional contacts. The fixed point gives exact total kinetic plus electric energy balance with each particle counted at first contact or the end of the flight. The theorem assumes a suitable family of driven paths and almost sure contact regularity. Construction of the flow, passage to continuous time and the full Poisson limit remain separate.

## Gaussian velocity refresh and current dissipation

The [current estimate](../../PlasmaLean/Design/CircularMovingGraphBathOU.lean) follows from velocity integration by parts for a differentiable density with integrable gradient and finite Fisher term. For a finite time step the [Gaussian refresh](../../PlasmaLean/Design/CircularMovingGraphOUKickDrop.lean) decreases relative entropy by at least the loss in squared mean speed divided by twice the thermal variance. Translated Maxwellians attain equality. The [dual estimate](../../PlasmaLean/Design/CircularMovingGraphOUKickDual.lean) controls the incident current with coefficient θ(1+2γh)/γ for velocity variance θ, friction γ and step h. This verifies the collision part of a proposed splitting argument. A self-consistent continuum kinetic solution remains to be formalized.

## Conditional retention with a common electrostatic field and bath collisions

The [retention theorem](../../PlasmaLean/Design/CircularMovingGraphBathControl.lean) combines two estimates on any pulse prefix satisfying the supplied kinetic balances. Grounded weak Poisson and integrated charge continuity cancel the field work for continuous current. An outgoing entropy test with a variable offset controls energy loss. Number continuity tested off a strip and a Fisher bound on the number current close the estimate. With normalization by L³, for 0 < d ≤ 1 and L ≥ 2/d¹⁴ the particle loss is at most 3Cd⁴, the sum of heat loss, relative entropy, field energy and dissipation is at most 8Cd², and weighted bulk deviations are at most 9Cd under the indicated exponential moment bound. These are global absolute errors in volume units. The hypotheses require a common physical bath temperature, or another derivation of the same work coefficient. No absorbing multispecies solution or physical collision law for the constructed coils is supplied, and radial relative budgets do not follow for arbitrarily small volumes.

## A common finite interval for weak ideal motion and particle retention

The [common family](../../PlasmaLean/Design/CircularMovingGraphCoilCommon.lean) supports both models on the same fixed-pressure spatial dilations. For any pulse factor τ > 0 and tolerance δ > 0 there is a positive threshold η independent of size L and nonnegative compressibility. Initial squared shifted displacement norm plus L² times squared velocity norm below η keeps the same quantity and both weighted interface Fourier sums below δ up to Lτ. For every fixed finite list of species and tolerances, all sufficiently large L also give [core and shell exit estimates and thermal histories](../../PlasmaLean/Design/CircularMovingGraphLinearWindowThermal.lean) on this interval. The prescribed-field histories use an enclosing absorbing boundary and velocity reversals. No feedback between the weak dynamics and transport is included. The bounds on normal traces are Sobolev bounds, without pointwise clearance.

## Conservative weak linear evolution on the effective energy domain

For each [realized coil equilibrium](../../PlasmaLean/Design/CircularMovingGraphCoilWeak.lean), the [weak evolution theorem](../../PlasmaLean/Design/CircularMovingGraphWeakEvolution.lean) completes all smooth admissible motions in the norm obtained by adding a multiple of unit-density displacement mass to the ideal action. Project off the kernel of the extended mass map. This minimizes energy at fixed displacement, [preserves both normal Fourier traces](../../PlasmaLean/Design/CircularMovingGraphActiveHeights.lean) and [preserves the positivity test](../../PlasmaLean/Design/CircularMovingGraphActiveSign.lean). For every initial state on this effective domain and every velocity in the closure of the kinetic range, [the evolution](../../PlasmaLean/Design/CircularMovingGraphActiveDynamics.lean) exists uniquely for all nonnegative times, conserves energy and satisfies an exponential estimate. The same constants work for all nonnegative compressibilities. These are weak equations for the whole-exterior ideal form. The conducting-wall law, equivalence with the full linearized physical model, boundedness for infinite time, nonlinear stability and transport remain separate questions.

## Strong limit construction for an implicit skew evolution

The [abstract theorem](../../PlasmaLean/Design/CircularMovingGraphSkewEvolution.lean) constructs a unique continuous solution of (Kw)′ = w + KBw for any bounded injective skew operator K on a real Hilbert space and bounded perturbation B. Shifted inverses give regularized paths. A [direct comparison](../../PlasmaLean/Design/CircularMovingGraphSkewCauchy.lean) proves uniform convergence on bounded positive time intervals first on the range of K and then by density. Uniqueness uses the primitive of the difference. This argument does not require a basis of normal modes or a compact inverse.

## Global Galerkin motions for arbitrary finite interface families

The [coil family](../../PlasmaLean/Design/CircularMovingGraphCoilGalerkin.lean) now has global finite-dimensional variational evolutions. Every finite-dimensional space of independent periodic C¹ height pairs admits a [linear lift](../../PlasmaLean/Design/CircularMovingGraphTrial.lean) with injective kinetic map for every positive scale. For any trial map with injective kinetic map, [Galerkin evolution](../../PlasmaLean/Design/CircularMovingGraphGalerkin.lean) exists for every initial displacement and velocity in the trial space. It conserves energy and satisfies the preceding growth estimate for nonnegative compressibility. The exponent is independent of the trial space. The lifts need not minimize exterior energy. Neither convergence to the full evolution nor stability of all modes follows.

## Displacement mass bound and conditional pulse growth

The [coil theorem](../../PlasmaLean/Design/CircularMovingGraphCoilGrowth.lean) gives a positive constant Λ independent of nonnegative compressibility for each realization. A thin extension of the two Fourier tests and Stokes control the finite correction by arbitrarily little frozen magnetic energy and a finite multiple of bulk displacement mass. Thus [the action](../../PlasmaLean/Design/CircularMovingGraphActionLower.lean) is at least −Λ times the mass at unit density. Spatial dilation by L at fixed field and pressure multiplies action by L and mass by L³ at fixed displacement amplitude. On intervals T ≤ Lτ the [conditional energy estimate](../../PlasmaLean/Design/CircularMovingGraphScaledControl.lean) has factor exp(2√Λ τ). Existence of the full evolution, control of interface displacements, positivity of the finite matrix and joint thermal performance remain open.

## Exact finite-dimensional reduction of the realized ideal action

The [coil theorem](../../PlasmaLean/Design/CircularMovingGraphCoilReduction.lean) selects a common finite set of interface Fourier modes for all nonnegative compressibilities. Prescribe attainable coefficients on both interfaces and take the infimum of the ideal action over all compatible motions. The lower bound in [action_garding](../../PlasmaLean/Design/CircularMovingGraphFullGardingAction.lean) makes this finite. The [reduced quadratic form](../../PlasmaLean/Design/CircularMovingGraphExactReduction.lean) retains coupling to all other modes and can be approached arbitrarily closely. Nonnegativity of the original action is equivalent to positive semidefiniteness of its [finite matrix](../../PlasmaLean/Design/CircularMovingGraphReductionMatrix.lean). Entries still involve infinite-dimensional infima. Their signs, attainment, dynamical stability and pulse performance remain open.

## Minimum exterior response and finite negative index

The [coil response theorem](../../PlasmaLean/Design/CircularMovingGraphCoilResponse.lean) supplies a finite-energy exterior variation for every C¹ shell displacement and its outer normal velocity. A compact extension gives one frozen field. Orthogonal projection in the exterior L² space gives the unique least-energy weak response up to almost-everywhere equality. Any other response adds the squared norm of the difference divided by permeability. No extra period or conducting-wall constraints are imposed. [Finite index](../../PlasmaLean/Design/CircularMovingGraphIdealIndex.lean) bounds the dimension of any real linear family of height pairs admitting negative energy in every nonzero direction by four times the size of an exceptional Fourier set. A negative direction can still mix arbitrarily high modes with low ones.

## High-frequency ideal energy on the realized equilibrium

The [ideal energy estimate](../../PlasmaLean/Design/CircularMovingGraphCoilIdealHigh.lean) now applies to periodic C¹ normal heights on the actual pressure interfaces, with arbitrary C¹ displacements in each plasma region sharing only the inner normal velocity. The magnetic variations are the curls of the displacement crossed with the local field. The surface potentials are the area-weighted inward derivatives of the one-sided magnetic pressure differences. An exterior variation must have finite energy and satisfy the weak linearized flux condition. Full Parseval and uniform tests over finite frequency sets replace the polynomial assumption. Outside a finite band, the ideal quadratic form is nonnegative and controls both half-order trace sums. Neither the sign for coupled low modes nor full dynamic stability is settled.

## Half-order control on the two realized pressure interfaces

For [coil_equilibrium_high](../../PlasmaLean/Design/CircularMovingGraphCoilHigh.lean), choose any two continuous surface potentials on the displaced pressure interfaces. Outside a finite band of Fourier modes, the sum of the three magnetic variation energies plus both surface terms controls the half-order norms of both polynomial normal displacements. The estimate assumes four weak flux identities against compactly supported C² tests vanishing on the opposite interface. The proof transfers test functions through the common diffeomorphism, uses inverse angular frames including the surface density, then absorbs the continuous potentials at high frequency. The excluded band may depend on the realized equilibrium and potentials. The estimate leaves the low modes and their coupling open.

## Uniform trace independence and time-averaged centered energy

For [coil_equilibrium_transverse](../../PlasmaLean/Design/CircularMovingGraphCoilTransverse.lean) each realized pressure interface has a common positive lower bound on the least singular value of the two physical magnetic traces, uniform for all sufficiently thin winding tubes in the chosen family. This supplies tangential directional control without settling the lower-order stability terms. For sign kicks [kick_energy](../../PlasmaLean/Design/CircularMovingGraphKickEnergy.lean) identifies exact conversion of pre-kick bulk energy into centered energy when the surviving density is positive. The bulk correction is at most δ²/(1−δ) times the initial kinetic inventory at each observed prefix. The instantaneous centered rate criterion requires absolute continuity of this correction. Instead [average_thermal](../../PlasmaLean/Design/CircularMovingGraphAverageThermal.lean) gives a signed rate for a forward average over width w, with absolute cumulative change at most δ/(1−δ) times the initial kinetic inventory and observations through P+w for a pulse of length P. This statement does not replace the instantaneous energy requirement.

## Weak particle continuity, charge residuals and reference stability at high frequency

The [weak continuity theorem](../../PlasmaLean/Design/CircularMovingGraphWeakContinuity.lean) differentiates the surviving particle density tested against any compactly supported C¹ function inside the absorbing region, between kicks. The derivative pairs its gradient with the first velocity moment. The velocity-weighted phase identity also holds for kinetic energy. For initially neutral D, T and electron populations, [charge_budget](../../PlasmaLean/Design/CircularMovingGraphChargeTriple.lean) bounds every integrated outward charge prefix in elementary charge units by δ times the initial electron count. Local density and current residuals follow from the lost moments. These estimates do not enforce instantaneous ambipolarity or solve the electric field. Independently, [ideal_high](../../PlasmaLean/Design/CircularMovingGraphIdealTrace.lean) removes the auxiliary shift for polynomial normal traces vanishing on a common finite band of modes of both reference interfaces. The exact quadratic energy then controls the half-order trace norm. Low-mode coupling and transfer to the moved equilibrium remain open.

## One protected region for both invariant magnetic tori

In [coil_equilibrium_protected](../../PlasmaLean/Design/CircularMovingGraphCoilProtected.lean) one open absorbing region contains the closed outer magnetic core and has closure inside the high-pressure region. Every embedded toroidal control volume contained in that closed core has a signed particle and kinetic-energy inventory balance at every time prefix in the common sign-reversal window. In particular the same ensemble works inside both invariant tori. The proof covers a Lipschitz image of a parameter square by order t⁻² balls of radius order t. Every inner layer of thickness t lies in the enlarged balls and has volume bounded by a constant times t. The layer constant can depend on the control volume. No foliation by invariant tori or pointwise boundary flux law follows.

## Mean-subtracted temperatures and integrated signed inventory rates

For [coil_equilibrium_thermal](../../PlasmaLean/Design/CircularMovingGraphCoilThermal.lean), the fixed-interval elastic velocity reversal model gives pointwise centered temperatures between (1−2δ)T₀ and T₀/(1−δ) throughout a common quadratic time window for 0 < δ < 1/2. The Gaussian density exp(−β‖v‖²) has T₀ = 1/(2β) in squared-speed units. For either particle or raw kinetic-energy weight, every measurable protected subvolume with a linear inner boundary-layer estimate has a Lipschitz forward inventory g. Its signed outward rate −g′ integrates to g(0)−g(T) in [0,δg(0)] at every time prefix. The proof uses exact Liouville duality and a speed-dependent crossing layer between kicks. Every ball has coefficient 4πR². This is a net inventory rate. The surface trace formula, physical collisions, reaction terms and electric closure are still open.

## Interior Maxwellian inventories through every partial flight

For [coil_equilibrium_inventory](../../PlasmaLean/Design/CircularMovingGraphCoilInventory.lean), choose finitely many open absorbing regions inside a compact part of the plasma core and compact observation sets inside them. The initial density is spatially uniform with Maxwellian velocities. At each fixed species-dependent interval, retain or reverse velocity with equal probability. For every positive tolerance δ there is c > 0 such that at all sufficiently large dilations L and every time in [0,cL²], the surviving number and kinetic energy fractions exceed 1−δ pointwise on each observation set. The weak inequality holds on every measurable subvolume, including arbitrarily small ones. [Forward and backward duality](../../PlasmaLean/Design/CircularMovingGraphInventoryDual.lean) identifies this survival factor against all nonnegative measurable phase observables. The unfinished leg uses a compact buffer before the repeated-flight estimate. This is a prescribed elastic sign law. Kinetic energy includes bulk motion. Electric closure, reaction sources, realistic collisions, signed flux rates and moving-interface stability remain open.

## Quadratic retention with repeated symmetric velocity redirections

For [coil_equilibrium_scattering](../../PlasmaLean/Design/CircularMovingGraphCoilScattering.lean), fix finitely many open launch cells in a compact part of the plasma core. Each species has a positive flight duration and a Maxwellian speed distribution. At each leg, including the first, a fair sign selects one of two opposite velocities at that speed. Finite mixtures and adaptive axes are allowed. For a spatial dilation L, the two displacements sum to order 1/L because the field varies slowly. Stopping the squared displacement estimate gives a common time cL² for any specified positive upper bound on the first-exit fraction. A measurable upper envelope controls both number and initial energy including the velocity tail. This is an elastic random-flight model with exact magnetic Lorentz legs. It does not supply a Coulomb collision law, self-consistent electric field, reactions or the all-radius C2/C5 budgets.

## Fixed-pressure spatial dilation and quadratic retention times

Theorem [coil_equilibrium_spatial](../../PlasmaLean/Design/CircularMovingGraphCoilSpatial.lean) keeps the two pressure values and magnetic field strength at corresponding points while multiplying every length by L. The finite-radius windings carry L times the integrated currents with current density divided by L. Biot–Savart fields, weak stress balance and embedded current-free transform pass to the dilated device. For any finite species list and any positive tolerance the two interior cells retain the collisionless Maxwellian particle and initial energy fractions up to times cL² for all sufficiently large L, with c positive and independent of L. This gives no numerical guarantee at fixed dimensions. Separately, a reference-interface projection gives a sufficient ideal work inequality conditional on a sign of the pressure pairing. That sign and its transfer to the realized interfaces remain open.

## Collisionless retention on a linear time window and ideal work in the bulk

For the field and two nested tori in [coil_equilibrium_pulse](../../PlasmaLean/Design/CircularMovingGraphCoilPulse.lean), take any finite list of nonzero charge-to-mass ratios and positive inverse velocity temperatures, and any positive loss tolerance. For all sufficiently large field multipliers L, a common time window of length cL with c positive keeps both the Maxwellian particle fraction and the initial kinetic-energy fraction making first exit below tolerance. The two launch cells are the inner torus core and the region between the magnetic tori, both inside the higher-pressure plasma. Field amplification multiplies winding currents by L and pressures by L². This collisionless result has no electric field or kinetic closure. Separate ideal work and magnetic energy identities apply to perturbations compactly supported inside either plasma region. Moving-interface stability and the full operational C2 and C5 budgets remain open.

## Strict nesting and embedded current-free transform for the realized field

Theorem [coil_equilibrium_transform](../../PlasmaLean/Design/CircularMovingGraphCoilTransform.lean) proves the embedded C1 clause on two analytic irrational field tori in the realized equilibrium. Their enclosed cores are strictly nested, and the outer closure lies in the open plasma core. Uniform control over a full turn preserves the physical poloidal angle, with one poloidal winding and zero toroidal winding. The magnitude of each transform is at least one third. For every choice of the two measuring angles the enclosed currents vanish by vacuum regularity in the protected tube. The conclusion concerns the two interior tori. The pressure interfaces can carry currents. Finite-pressure stability, neoclassical loss bounds and thermal pulse performance remain open.

## Two analytic irrational field tori in the realized coil equilibrium

Theorem [coil_equilibrium_tori](../../PlasmaLean/Design/CircularMovingGraphCoilTori.lean) gives two disjoint embedded analytic magnetic tori inside the open core of the same finite-radius coil equilibrium. Each carries the irrational rotation of its reference section. The proof obtains common complex neighborhoods from compact control of the perturbed returns, including a small displacement of the image away from the reference graph. Strip interpolation transfers a small real residual to the analytic iteration. Uniform intersection estimates remove the mean obstruction, and the converged analytic graphs suspend to tori of the piecewise physical field. This result preserves the strength, global core flow and stress balance conclusions. Nesting of the two displaced tori, geometric poloidal winding, thermal transport and stability require additional arguments.

## Strength variation and positive angular speed in the realized core

In [coil_equilibrium_strength](../../PlasmaLean/Design/CircularMovingGraphCoilStrength.lean), the normalized magnetic strength differs from 2 − cos t by less than one quarter along the reference circle. Its values at angles zero and π differ by more than one, excluding invariance under rotations about the vertical axis. Strength and angular speed both exceed one half on a closed tube of positive radius inside the realized core. The reference circle need not be an orbit. Separately, joint convergence of the lifted returns yields uniform graph intersection estimates and common complex disks for nearby fields without assuming persistence of the reference graph.

## Global core field lines and two intersection bands

For the same realized equilibrium, [coil_equilibrium_hits](../../PlasmaLean/Design/CircularMovingGraphCoilHits.lean) proves that the open core contains the base point of the reference circle. Each initial point in that core admits a unique global field line of the piecewise magnetic field, and the line stays in the core for all time. Tangency supplies local boundary solutions and uniqueness prevents crossings. On two disjoint interior collars a filled return disk gives a magnetic action primitive. Each twice continuously differentiable degree-one curve meets its return image provided both stay in the selected section band and both have strictly positive horizontal derivative. These results leave persistence of individual invariant tori and charged particle transport open.

## Two twisting return maps inside one coil equilibrium

The theorem [coil_equilibrium_dynamics](../../PlasmaLean/Design/CircularMovingGraphCoilDynamics.lean) gives a single displaced equilibrium with two disjoint interior collars around nested reference tori. The rescaled core field has degree-one return maps preserving magnetic area and satisfying signed twist bounds on both bands. A boundary representation controls the field on compact subsets of the reference core. Interior harmonic estimates then give simultaneous accuracy through any prescribed finite derivative order there. The compact set, order and tolerance are chosen before the coils. Persistence of invariant tori for the displaced field remains open.

## Exterior cancellation and preservation of both pressure domains

The [coil existence theorem](../../PlasmaLean/Design/CircularMovingGraphCoilExistence.lean) now proves zero meridional circulation of the total exterior trace on the displaced outer face. The proof transports the vacuum period through a collar and uses exactness of the harmonic correction. A single regular homeomorphism carries both domains and fixes the marked point and any prescribed closed set disjoint from the reference faces. Consequently the pressure on this set is unchanged. The field still varies there.

## Positive-volume current and the displaced inner meridian

The strengthened [existence theorem](../../PlasmaLean/Design/CircularMovingGraphCoilExistence.lean) retains the pressure jumps on both displaced interfaces and allows arbitrary open conditions on the graph and trace modes near their base values. The incident jet is nonzero, hence the mount count is positive, the amplitudes are nonzero as a vector and the winding current has support of positive volume. The absolute shell circulation divided by permeability lies strictly between zero and the prescribed tolerance on every meridian of the displaced inner graph. This estimate concerns the shell trace. Cancellation at the outer surface and persistence of interior tori are separate questions.

## Existence of two-interface weak pressure equilibria with finite winding tubes

For any positive permeability and pressures p > q > 0, the [existence theorem](../../PlasmaLean/Design/CircularMovingGraphCoilExistence.lean) constructs the reference stack and the compatible exterior split. In every neighborhood of zero displacement and the scaled incident jet it produces a family of disjoint finite-radius coils and a stress equilibrium off their conductors. The small nonzero meridional period and two nested irrational field tori are proved for the reference field. Their persistence, stability and transport for the displaced field require further arguments.

## Finite-thickness coil equilibrium from a fixed reference stack

The [stack-to-coil theorem](../../PlasmaLean/Design/CircularMovingGraphStackCoils.lean) constructs a finite family of mounts with disjoint tubes for every sufficiently small positive radius. It realizes a jet and two graphs in any prescribed neighborhood of the scaled incident jet and zero deformation, and proves stress equilibrium away from the conductors. The proof derives loop membership, both physical control directions, projected period variation and pressure solvability. It still assumes a compatible fixed reference stack, an irrational marked outer field, a harmonic exterior decomposition and a surrounding thin vacuum region. It makes no confinement or transport claim.

## Joint pressure paths for the closed span of coil jets

The [loop pressure theorem](../../PlasmaLean/Design/CircularMovingGraphLoopPressure.lean) constructs four compatible trace maps for all incident increments from the closed loop span. Tau Ceti harmonic convergence and derivative estimates pass the vacuum equations to the limit using just the zeroth jet. The exterior Neumann family supplies all tangent responses. The projected period uses the combined flow period. The reference stack, its fixed incident decomposition and the base jet remain inputs. The theorem supplies the derivatives and graph realization needed by the nonlinear pressure argument.

## Classical harmonic Neumann correction up to the outer face

The [classical recovery theorem](../../PlasmaLean/Design/CircularMovingGraphIncidentClassical.lean) constructs a C¹⁹ representative from the weak incident correction. A compact normal extension matches the two Green traces. Successive powers of a defining function make its Laplacian divisible locally by the twentieth power, allowing C¹⁹ extension by zero and Poisson recovery. The [harmonic side theorem](../../PlasmaLean/Design/CircularMovingGraphIncidentHarmonic.lean) supplies a decaying potential, finite energy and pointwise tangency of the total field. The closed graph argument also yields bounded linear evaluations up to the boundary.

## Mixed periods suffice for the pressure equation

The [pressure argument](../../PlasmaLean/Design/CircularMovingControlPressure.lean) now uses the scalar projection of the derivative onto the reference shell field. The [direction theorem](../../PlasmaLean/Design/CircularMovingGraphShellDirection.lean) proves positivity of the combined period along the flow and constructs the required projected derivative even when the poloidal period is nonzero. The existing full derivative condition implies this test. The weak Neumann correction also depends continuously and linearly on the incident parameter under pointwise observation bounds.

## Weak incident correction and a sufficient shell period test

The [exterior Neumann theorem](../../PlasmaLean/Design/CircularMovingGraphIncidentLoad.lean) constructs the unique finite-energy gradient with the prescribed weak boundary load and proves local zero flux for its sum with the incident field. Regularity up to the surface remains to be proved. The separate [shell control lemma](../../PlasmaLean/Design/CircularMovingGraphShellControl.lean) converts scaling into a longitude derivative when the meridional period vanishes and the toroidal period is nonzero. The mixed-period reference shell does not satisfy the first condition.

## Joint traces with both pressure derivatives

The [joint pressure theorem](../../PlasmaLean/Design/CircularMovingGraphJointPressure.lean) supplies four trace maps differentiable at the reference point with both pressure paths, all incident derivatives and exact graph realization on one neighborhood. The shell derivative is a scalar multiple of the reference shell field. Its normalization to the required circulation remains separate, as does the construction of the fixed exterior family.

## Pointwise bounds suffice for exterior response

The [pointwise family theorem](../../PlasmaLean/Design/CircularMovingGraphPointwiseIncident.lean) constructs the displacement, orientation and support from the nested reference geometry. The closed graph theorem turns continuous linear evaluation at each exterior point into a bounded operator on the localized energy space. This removes separate assumptions on the observation and energy operators. The fixed regular tangent family and its harmonic correction are still required.

## Classical exterior fields for the entire incident family

The new [realization theorem](../../PlasmaLean/Design/CircularMovingGraphIncidentRealization.lean) derives the moving classical fields from the fixed reference family and graph geometry. The exterior weak equation supplies zero normal flux on one neighborhood for all increments. The two-derivative boundary pairing gives the curl identity, and local recovery supplies a vacuum representative tangent to the moved surface. The reference family, its observation bounds and its finite-energy decomposition remain inputs.

## Uniform realization of exterior incident increments

The [common transport primitive](../../PlasmaLean/Design/CircularMovingGraphSegmentCorrection.lean) works for all closed incident fields regular on the same open set. [Realization](../../PlasmaLean/Design/CircularMovingGraphIncidentFamily.lean) recovers the exterior correction and the normalized trace on every nearby graph from a regular assignment of backgrounds and classical representatives of their weak solutions. Both inputs still need to be constructed.

## Cartesian observations of all incident increments

[The exterior observation](../../PlasmaLean/Design/CircularMovingGraphExteriorObservation.lean) recovers the physical Cartesian trace in a common graph neighborhood whenever matching classical fields are supplied. Its derivative is in operator norm. [Tangential observations](../../PlasmaLean/Design/CircularMovingGraphTangentOperator.lean) use order nineteen regularity and bounded point evaluations of the reference field. Construction of that family and uniform physical realization remain.

## Uniform exterior solutions on the displaced shell

[The exterior operator](../../PlasmaLean/Design/CircularMovingGraphExteriorOperator.lean) realizes all weak corrections on one graph neighborhood, with angular coordinates of order eighteen. The [active operator theorem](../../PlasmaLean/Design/CircularMovingGraphActiveOperator.lean) verifies stability and load regularity. A bounded linear assignment of localized reference fields and their order nineteen regularity are still required. The operator acts in the regular gradient space before Cartesian trace recovery.

## A common neighborhood for weak incident responses

[The operator theorem](../../PlasmaLean/Design/CircularMovingGraphWeakOperator.lean) gives a differentiable family of solution operators on one graph neighborhood for a Banach space of incident increments. It uses the [regular subspace inverse](../../PlasmaLean/Design/CircularMovingOrbitResponseOperator.lean) and proves uniqueness in the ambient gradient space. The bounded localized field assignment, regular action and range of the load remain hypotheses.

## Joint traces from shell scaling and incident superposition

[Joint control](../../PlasmaLean/Design/CircularMovingGraphJointControl.lean) combines scaling of both shell traces with superposition of a linear exterior response on the same outer graph. The shape pressure paths are unchanged. The inner period derivative is a scalar multiple of the shell trace. The smooth operator family realizing the incident response and the prescribed longitude identity are still required.

## Simultaneous inner and outer pressure paths

[The fixed incident maps](../../PlasmaLean/Design/CircularMovingGraphIncidentPressure.lean) realize both pressure derivatives along every displacement ray at once. The [chosen harmonic shape](../../PlasmaLean/Design/CircularMovingGraphHarmonicShape.lean) retains a common weak representative for the three regions. The pressure rows therefore use the same spectral shape as the regular equilibrium theorem. The base jump and vacuum data remain hypotheses. Varying the period and incident control still requires simultaneous trace maps.

## Pressure variation along graph rays

[Material derivatives](../../PlasmaLean/Design/CircularMovingGraphRealizedMaterial.lean) follow from regular response, an identified weak shape datum and physical realization of the Cartesian observation. Uniqueness lets the proof use any weak correction supplied by that realization. [Pairing the two observations](../../PlasmaLean/Design/CircularMovingGraphMaterialPressure.lean) recovers the shape row of the pressure jump. Applying this to both interfaces of the same fixed incident family remains.

## Differentiable traces for a fixed incident field

[The trace theorem](../../PlasmaLean/Design/CircularMovingGraphFixedIncident.lean) now derives all four regular responses from the reference fields and geometry. Common compact windows isolate the interfaces. The metric perturbation uses Tau Ceti operator inversion, and local regularity gives square integrability on the compact support. The resulting four normalized Cartesian traces are continuously differentiable at zero in moving graph coordinates. Varying the incident field and solving the pressure equations remain open.

## Smooth trace selection under the regular response condition

[The fixed incident theorem](../../PlasmaLean/Design/CircularMovingGraphSmoothIncident.lean) gives four normalized Cartesian trace maps differentiable at zero with the prescribed base values and simultaneous realization. It assumes regular response of the weak equations on the active graph. [The Jacobian](../../PlasmaLean/Design/CircularMovingOrbitModelJacobian.lean) and [the determinant](../../PlasmaLean/Design/CircularMovingOrbitDeterminant.lean) admit differentiable representations on the matrix space. Inversion and assembly of the physical metric remain.

## Interior derivative convergence on moving vacuum domains

[The compact convergence theorem](../../PlasmaLean/Design/CircularMovingInteriorJets.lean) applies the Tau Ceti theorem `TendstoLocallyUniformlyOn.iteratedFDeriv_of_harmonicOnNhd` on an open thickening of each compact set. Given local uniform convergence of vacuum fields and eventual inclusion of every interior compact set, all spatial derivatives converge uniformly on each such set. This leaves convergence at the moving boundary open.

## Regular response for the projected graph metric

[The active response theorem](../../PlasmaLean/Design/CircularMovingGraphActiveResponse.lean) verifies that projected multiplication and forcing preserve the same regular gradient space. [Removing the constant part](../../PlasmaLean/Design/CircularMovingGraphSupported.lean) enforces support in the compact set shared by the deformation and the shifts. The proof still assumes a differentiable representation of the metric perturbation and compatible neighborhoods of the interfaces.

## Differentiability on a regular gradient space

[The regular response theorem](../../PlasmaLean/Design/CircularMovingGraphAction.lean) yields differentiable weak solutions if the metric perturbation has a differentiable lift to a coefficient space whose projected action and loads preserve the chosen gradient space. [Cartesian observation](../../PlasmaLean/Design/CircularMovingGraphRegularResponse.lean) then gives the reference value and differentiable traces. [The projected load](../../PlasmaLean/Design/CircularMovingOrbitActiveLoad.lean) preserves the concrete regularity class for active coefficients. [The coefficient space](../../PlasmaLean/Design/CircularMovingOrbitPresented.lean) has a Banach presentation. The metric lift and the joint application remain to be verified.

## Normalized traces and pressure from tangential measurements

[Normalized graph traces](../../PlasmaLean/Design/CircularMovingGraphNormalized.lean) have the prescribed base values, and scaling the physical fields and the incident jet preserves these normalized traces. The selection by choice gives no parameter regularity. [Tangential pressure variation](../../PlasmaLean/Design/CircularMovingGraphPressureComponent.lean) only needs the tangential material derivatives. [The coefficient formula](../../PlasmaLean/Design/CircularMovingOrbitTraceMaterial.lean) identifies those derivatives under the stated differentiability hypotheses. [Projected multiplication](../../PlasmaLean/Design/CircularMovingOrbitMultiply.lean) preserves the joint regularity space under the stated bounds.

## Cartesian spectral traces on both displaced interfaces

[Vector realization](../../PlasmaLean/Design/CircularMovingGraphVectorTraces.lean) proves OnGraphs for four order eighteen Cartesian traces with fixed incident data. [Chart derivatives](../../PlasmaLean/Design/CircularMovingSpectralChart.lean) and [dual vectors](../../PlasmaLean/Design/CircularMovingGraphDualFrame.lean) give [differentiable reconstruction](../../PlasmaLean/Design/CircularMovingGraphRebuild.lean) from the two tangential measurements. [A Banach space](../../PlasmaLean/Design/CircularMovingOrbitGenerator.lean) combines local and angular derivative conditions. The measurements still require differentiable dependence on displacement and controls.

## Sharp angular traces on the same realized graphs

[Simultaneous realization](../../PlasmaLean/Design/CircularMovingGraphSharpIncident.lean) proves OnGraphs and the four sharp tangential trace estimates for the same three fields and ambient map. The displacement has order nineteen and the reference fields are C¹⁹ near their active regions. [The trace operator](../../PlasmaLean/Design/CircularMovingOrbitDomain.lean) is bounded on the space defined by the two angular half-order estimates. Differentiability of the solution in this space remains open.

## Exterior realization without harmonic continuation

[Graph realization](../../PlasmaLean/Design/CircularMovingGraphIncident.lean) uses a finite energy harmonic correction on the original closed exterior, the incident field and compatible regular reference data. [Transport](../../PlasmaLean/Design/CircularMovingGraphCarry.lean) carries the old potential through the inverse motion. [Relative realization](../../PlasmaLean/Design/CircularMovingGraphRelativeRealization.lean) normalizes the new potential using decay far from the device. [Physical traces](../../PlasmaLean/Design/CircularMovingOrbitTraceStack.lean) identify the order eighteen coefficients with the tangential corrections on the recovered fields. [Parameter estimates](../../PlasmaLean/Design/CircularMovingOrbitSolve.lean) still require the concrete spaces and operator bounds.

## Reference corrections on a collar and order eighteen angular traces

[Continued reference fields](../../PlasmaLean/Design/CircularMovingGraphRealizedGraphs.lean) give OnGraphs when the base correction is harmonic with finite energy on an open enlargement of the exterior. [Small moves](../../PlasmaLean/Design/CircularMovingGraphContinued.lean) keep the displaced exterior inside this enlargement. For C¹⁹ reference data and order nineteen displacements, [the recovered stack](../../PlasmaLean/Design/CircularMovingOrbitRecovery.lean) has order eighteen coordinate trace coefficients on all four sides. Identification with the physical traces and differentiability in the parameters remain separate steps.

## Global exterior realization for a fixed incident field

[Moving graphs](../../PlasmaLean/Design/CircularMovingGraphRealizedGraphs.lean) satisfy OnGraphs when the fixed incident field already agrees with the outer reference trace and is vacuum and C¹⁴ throughout the interior of the control set. [Joining representatives](../../PlasmaLean/Design/CircularMovingGraphGlobalCorrection.lean) supplies the global C¹ field used for [the decaying correction](../../PlasmaLean/Design/CircularMovingGraphExteriorRealization.lean). The general base correction and differentiable dependence remain to be established. [Angular regularity](../../PlasmaLean/Design/CircularMovingOrbitCorrection.lean) gives a half-order difference estimate from displacement bounds and lower collar jets.

## Finite energy transport and the exterior primitive

[Restriction](../../PlasmaLean/Design/CircularMovingGraphFarField.lean) preserves the completed gradient space and the weak correction is harmonic away from the displacement. [Transport](../../PlasmaLean/Design/CircularMovingGraphTransportGradient.lean) preserves finite energy and incorporates the compact primitive. [Exterior recovery](../../PlasmaLean/Design/CircularMovingGraphExteriorHarmonic.lean) constructs a normalized harmonic potential given a global C¹ representative divergence-free in the moved exterior. Producing that representative still requires joining the local fields. [Collar estimates](../../PlasmaLean/Design/CircularMovingOrbitCollar.lean) verify the coefficient assumptions for the graph metric under the stated bounds.

## Local stress balance and the exterior trace condition

[Local graph fields](../../PlasmaLean/Design/CircularMovingGraphLocalGraphs.lean) inherit the pointwise tangent-vector statements required by [stress balance](../../PlasmaLean/Design/CircularMovingGraphLocalBalance.lean). The two pressure jumps imply local equilibrium. The passage to TraceVacuum still needs a finite energy exterior harmonic correction matching the outer trace. [Transport exactness](../../PlasmaLean/Design/CircularMovingGraphSegmentCorrection.lean) holds for a reference field curl-free in a neighborhood of the active exterior. [Difference estimates](../../PlasmaLean/Design/CircularMovingOrbitProfile.lean) control products and inversion under the stated bounds.

## Local classical vacuum fields tangent to both displaced interfaces

[Classical graph solutions](../../PlasmaLean/Design/CircularMovingGraphStackClassical.lean) now give three C² fields on a shared compact neighborhood of the moved outer core. Each field satisfies the vacuum equations in its own region within that neighborhood. Four pointwise tangency identities hold on the displaced faces. This uses fixed compatible reference data. The exterior harmonic correction with decay, parameter-dependent trace estimates and pressure balance still need to be assembled. [Jacobian difference bounds](../../PlasmaLean/Design/CircularMovingOrbitJacobian.lean) apply the displacement energy to the translated spatial derivatives.

## Classical representatives on compact physical windows

[Graph recovery](../../PlasmaLean/Design/CircularMovingGraphStackRecovery.lean) constructs the three weak corrections and proves that their full transported fields have C² representatives on every compact subset of the interior of the control region, separately on each side of each face. The argument uses [local integrability](../../PlasmaLean/Design/CircularMovingGraphWindowIntegral.lean), the moved Green data and local Poisson recovery. The representatives can depend on the window. Pointwise field equations, tangency and parameter derivatives require additional arguments. [Dyadic descent](../../PlasmaLean/Design/CircularMovingOrbitDescent.lean) controls lower differences given the top estimate and bounds on translated stencils.

## Four angular derivatives with two weak Cartesian derivatives

The [weak vacuum theorem](../../PlasmaLean/Design/CircularMovingGraphStackVacuum.lean) now supplies H² collar control for angular derivatives through order four on all four sides. The displacement is smooth off the two faces. [Collar jets](../../PlasmaLean/Design/CircularMovingGraphCascadeSides.lean) and the [conditional orbit estimate](../../PlasmaLean/Design/CircularMovingConeOrbit.lean) separate these bounds from the remaining metric and forcing estimates. [Local Poisson recovery](../../PlasmaLean/Design/CircularMovingGraphLocalRecover.lean) recovers a C² scalar representative on compact subsets from the localized Green identity.

## Matching the full current on a displaced interface

[Physical boundary matching](../../PlasmaLean/Design/CircularMovingGraphMovedCurrent.lean) turns the full current on rotated gradient tests into Green data on the displaced face. The scalar extension has compact support away from a prescribed closed obstacle, and its Laplacian and first two derivatives vanish on the face. [Moved Green identities](../../PlasmaLean/Design/CircularMovingGraphMovedGreen.lean) supply the three domain signs. The [collar product estimates](../../PlasmaLean/Design/CircularMovingConeProduct.lean) use local bounds for translated increments and hypotheses on matrix differences. Local recovery and the sharp nonlinear estimates remain to be assembled.

## The physical weak solution uses the damped displacement

[Damped domains](../../PlasmaLean/Design/CircularMovingSmoothLiftDomains.lean) now supply the displacement in [the full weak vacuum theorem](../../PlasmaLean/Design/CircularMovingGraphStackVacuum.lean). The same displacement realizes both surface heights, carries both domains and has the dyadic energy estimate for compatible shifts. The [vector collar bound](../../PlasmaLean/Design/CircularMovingConeVector.lean) gives essential boundedness near a compact face from two weak Cartesian derivatives and the one-sided geometry. Applying this to all required nonlinear differences remains open.

## Both weak vacuum identities for the full transported fields

[Total curl and flux](../../PlasmaLean/Design/CircularMovingGraphStackVacuum.lean) now hold on the same three physical domains. For tests compactly supported inside the control region, the curl pairing is the sum of an explicit reference field term and a correction current on each face. The [two damped extensions](../../PlasmaLean/Design/CircularMovingSmoothLiftPair.lean) admit common translations with square estimates. A [cone average estimate](../../PlasmaLean/Design/CircularMovingConeBound.lean) controls a scalar H² field locally on a bounded window with inward cones. The physical identities are weak and do not yet give classical boundary values.

## Zero weak flux of the full fields on the displaced domains

[Weak tangency](../../PlasmaLean/Design/CircularMovingGraphStackFlux.lean) now holds for the transported sum of each reference field and its nonlinear correction. The tests have compact support in the interior of the reference control region, which avoids imposing integrability at infinity. The same three corrections satisfy the four curl pairings. The [translated collar bound](../../PlasmaLean/Design/CircularMovingSmoothLiftBundle.lean) requires a shift acting by translation on the whole collar. The [pullback recurrence](../../PlasmaLean/Design/CircularMovingOrbitShiftRate.lean) reduces half-order control to mixed estimates. Classical recovery and parameter derivatives remain open.

## Orientation and curl pairings for the actual small graphs

[Graph transport](../../PlasmaLean/Design/CircularMovingGraphOrientation.lean) proves uniform invertibility and positive determinant at every point for small supported graph displacements. All four current pairings therefore hold on the physical domains of the same three weak solutions. This concerns curl tests of the corrections. Divergence tests and classical recovery still need to be combined with the reference fields. [Local difference estimates](../../PlasmaLean/Design/CircularMovingOrbitDifferenceBound.lean) supply the dyadic bounds for smooth factors in translated equations.

## Curl tests on displaced domains and smooth collar extensions

[Transport of the four currents](../../PlasmaLean/Design/CircularMovingGraphPiola.lean) follows by pulling back the test covector and cancelling the symmetric second derivative of the deformation. This gives physical curl integrals of the transported corrections, assuming an orientation-preserving C³ homeomorphism with invertible derivative. [Damped displacement](../../PlasmaLean/Design/CircularMovingSmoothLiftBand.lean) gives an ambient extension with the prescribed trace. The [flat square estimate](../../PlasmaLean/Design/CircularMovingSmoothLiftSquare.lean) and [discrete product criterion](../../PlasmaLean/Design/CircularMovingOrbitDifference.lean) leave the curved estimates and nonlinear trace derivatives open.

## Tangential currents for the nonlinear corrections

[Four reference currents](../../PlasmaLean/Design/CircularMovingGraphCurrents.lean) represent the three nonlinear weak corrections against curls of compact C² tests. For graph order at least 19 and C¹⁴ reference data near the displacement support, each current is C⁹ in the surface variables. The proof uses angular regularity alone. Separately, [dyadic differences](../../PlasmaLean/Design/CircularMovingTangentialDifference.lean) give a sufficient half-order trace criterion, with a [phase estimate](../../PlasmaLean/Design/CircularMovingTangentialSquare.lean) and [damped extension bound](../../PlasmaLean/Design/CircularMovingSmoothLiftDifference.lean). Physical recovery and differentiability of the nonlinear trace maps remain open.

## Construct the regular shell response in the equilibrium theorem

[Regular equilibrium](../../PlasmaLean/Design/CircularMovingRegularEquilibrium.lean) uses the constructed shape derivative at pressure order at least 18. A fourth-order correction makes the Laplacian and its first two derivatives vanish on each face, giving a globally C² shell field. This removes the separate linear solvability and shell regularity hypotheses. The nonlinear trace maps, their identification along pressure paths, vacuum realization and control variations remain hypotheses.

## Classical linearized vacuum response from the geometry of two faces

[Harmonic shape solvability](../../PlasmaLean/Design/CircularMovingGraphHarmonicShape.lean) constructs a ShapeDerivative for every pair of periodic C¹⁵ heights on nested outward faces with compact closed cores. The spectral version accepts displacement order at least nineteen. Approximation by test gradients gives primitives on the interiors. Normal segments continue them across the faces and a partition of unity glues these extensions. The exterior potential has a finite limit at infinity, which is subtracted. All four normal conditions follow from the weak equations. This solves the fixed linearized boundary problem. Differentiable nonlinear trace maps and their identification with this solution remain separate tasks.

## Classical vector representatives through the boundary for all three weak shape fields

[Classical fields](../../PlasmaLean/Design/CircularMovingGraphClassicalFields.lean) constructs global C¹ representatives of the three weak vector fields for angular order at least fourteen and periodic C¹¹ heights, agreeing almost everywhere on the respective regions. The proof combines the normal and tangential boundary functionals into scalar Green data. A compact extension matches those data and makes the Laplacian and its first derivative vanish on the interface. Zero extension of the residual source then gives a C¹ Poisson problem in all of space. This proves regularity of the linearized vector fields. It leaves the global potentials, their exterior normalization and the nonlinear trace problem to be addressed.

## Second Cartesian derivatives and boundary currents for weak shape fields

[Second derivatives](../../PlasmaLean/Design/CircularMovingGraphMixedShape.lean) follow on collars on all four sides when the angular order is at least two. The proof differentiates the coupled divergence identity and extracts mixed derivatives using commuting shifts. [Boundary currents](../../PlasmaLean/Design/CircularMovingTangentialStack.lean) represent the weak curl pairing against compact smooth tests. Angular order n gives a negative half-order trace estimate with n derivatives, yielding a Cᵐ density when m+5 ≤ n. These identities do not by themselves construct the classical volume representatives or prove differentiable dependence of their traces.

## Interior regularity by compact Newtonian tests

[Interior recovery](../../PlasmaLean/Design/CircularMovingGraphWeakHarmonic.lean) gives a C¹ representative of every weakly divergence-free element of the gradient space on the set of points whose closed ball of a fixed positive radius lies in the domain. The proof reduces the vector equation to three scalar weak Laplace equations. Differences of regularized Newtonian potentials are compact tests, with convergence at Lebesgue points. The [Poisson formula](../../PlasmaLean/Design/CircularMovingGraphPoisson.lean) also handles compact C¹ volume sources. The interior conclusion alone gives no regularity across an interface.

## Linearized weak fields from face data and first Cartesian derivatives on all four sides

[Weak shape fields](../../PlasmaLean/Design/CircularMovingGraphWeakShape.lean) exist uniquely for periodic heights of class Cⁿ⁺¹ with n positive. Compact curl lifts require only the reference traces. The fields have zero weak divergence, angular derivatives through order n and first weak Cartesian derivatives locally in L² up to all four boundary sides. Classical harmonic representatives would therefore yield the required shape derivative. Separately, [moving graph corrections](../../PlasmaLean/Design/CircularMovingGraphNormalStack.lean) have first weak Cartesian derivatives on fixed collars at every sufficiently small displacement of order at least seven. This second result uses local reference fields. Neither result yet supplies a classical boundary trace.

## Weak derivatives up to the interfaces and recovery of the four normal traces

[Response shape](../../PlasmaLean/Design/CircularMovingGraphRepresentative.lean) proves uniqueness in the gradient space and derives all four normal traces once the three weak responses have classical harmonic representatives. Compact tests isolate each interface. The reference fields now need C² regularity only near the relevant closed regions inside the control region. [Correction derivatives](../../PlasmaLean/Design/CircularMovingGraphNormalGraph.lean) obtains locally square integrable weak derivatives in every direction for the two tangential contractions and the conormal flux of the weak correction. Closedness controls the first two components and divergence controls the flux. Recovering Cartesian derivatives and constructing classical representatives remain open.

## The three weak Eulerian responses on the same moving graphs

[Graph stack](../../PlasmaLean/Design/CircularMovingGraphStack.lean) constructs the two moving graphs and all three weak correction families for fixed C² extensions of the reference fields, with the vacuum equations required on each side inside the control region. At each sufficiently small displacement the solution admits a strong angular derivative in the energy norm. At zero, subtracting the gradient of the contraction with the velocity converts the material derivative to an Eulerian derivative. Its weak load is the inner work in the core, outer minus inner work in the shell, and negative outer work in the exterior. Tangential label drift cancels. This leaves the construction of classical traces, their dependence on parameters and the changes of incident fields and periods open.

## Tangential regularity of weak solutions under ambient translations

[Gradient regularity](../../PlasmaLean/Design/CircularMovingGraphRegularityData.lean) proves differentiability through order n of the pulled gradient in the energy norm along a domain-preserving ambient shift. The coefficient is Cⁿ and equal to the identity off a compact set, the compressed operator is invertible and the source is compactly supported and Cⁿ. The proof transports the operator and source together and differentiates the inverse. Tangential energy estimates alone leave normal derivatives and boundary trace bounds open.

## Differentiating the weak correction for the actual graph metric

[Graph response](../../PlasmaLean/Design/CircularMovingGraphWeakResponse.lean) gives the unique small-parameter weak correction in the closed gradient space and proves C¹ dependence at zero. A fixed reference covector needs finite energy only on the compact region of deformation. The proof differentiates the inverse Jacobian and determinant in the uniform norm, then compresses the metric to gradients. Against any gradient test the derivative is the negative pairing with the metric variation acting on the reference field. This fixes the load in the energy equation. Identifying the Eulerian correction and obtaining classical boundary traces require further arguments.

## Simultaneous ambient deformation of the nested graphs

[Graph domains](../../PlasmaLean/Design/CircularMovingGraphDomains.lean) constructs a single linear extension of the two Fourier displacements at order at least six. Its compact support avoids the reference point and lies in the interior of the control region. For small amplitudes the resulting global C² diffeomorphism realizes both prescribed graphs, transports both cores and their neighbourhoods, and preserves strict nesting and containment. This proves geometric stability from the reference stack, positive radii, outward collars and strict inclusions. The regularity of the vacuum traces still requires a separate argument.

## Equilibrium on prescribed meridional graphs

The [material equilibrium theorem](../../PlasmaLean/Design/CircularMovingMaterialEquilibrium.lean) specifies both graph maps in the conclusion. A [meridional transverse direction](../../PlasmaLean/Design/CircularMovingMeridionalGraph.lean) has unit normal component and fixes azimuth. [Differentiated tangency](../../PlasmaLean/Design/CircularMovingFirstTangency.lean) gives the angular divergence datum with either chart orientation. The constant base jump cancels common tangential drift in the [pressure derivative](../../PlasmaLean/Design/CircularMovingMaterialRow.lean).

The four Neumann traces, the pressure paths and exterior tangency on dipole paths now follow from graph realization, harmonic corrections and material derivatives. [Incident realization](../../PlasmaLean/Design/CircularMovingIncidentRealized.lean) supplies a vacuum field on the complement of the dipole centre inside the incident domain. The nonlinear vacuum family, the differentiable fields and their physical variations remain inputs.

## Pressure differences under moving surface labels

The [pressure path criterion](../../PlasmaLean/Design/CircularMovingPressurePath.lean) isolates the scalar derivative used by the pressure equation. The original normal motion still implies the criterion. The equilibrium results now take this weaker derivative hypothesis so they can also apply to motions that change the angular labels. This distinction matters because the cylindrical parametrization holds the azimuth fixed while a surface normal can have an azimuthal component.

## Pressure estimates from the moving vacuum data

[Physical equilibrium](../../PlasmaLean/Design/CircularMovingPhysicalEquilibrium.lean) dispenses with the matrix decay and angular derivative hypotheses. [Mode loads](../../PlasmaLean/Design/CircularMovingAtomLoads.lean) and the [inverse metric estimates](../../PlasmaLean/Design/CircularMovingJetPair.lean) give the [magnetic estimate](../../PlasmaLean/Design/CircularMovingMagneticRepresentation.lean) on all three domains. The [full angular estimate](../../PlasmaLean/Design/CircularMovingPhysicalOrbit.lean) adds the two surface mass terms and identifies the result with the rotation of each real matrix entry.

The resulting theorem remains conditional on the geometric and control data, the four differentiable vector traces, shape corrections and their motion identities, and a nearby vacuum realization. These inputs still have to be constructed. The conclusion concerns stress equilibrium off winding tubes and does not imply transport or stability.

## Smooth loads in the completed gradient spaces

[Restricted test gradients](../../PlasmaLean/Design/CircularMovingLoadRiesz.lean) have dense range. The work functional factors through this restriction, even when the restriction has a kernel. [Scalar differentiation](../../PlasmaLean/Design/CircularMovingWorkDerivative.lean) and a [uniform remainder estimate](../../PlasmaLean/Design/CircularMovingStrongDerivative.lean) give [Hilbert norm smoothness](../../PlasmaLean/Design/CircularMovingSmoothLoads.lean) of each translated load. Every derivative at zero has a uniform bound proportional to the square root of the polynomial mode mass.

[The metric operator](../../PlasmaLean/Design/CircularMovingMetricOperator.lean) varies smoothly and equals the identity at zero. [Pulled shape equations](../../PlasmaLean/Design/CircularMovingPulledShape.lean) identify the three weak problems and the magnetic energy. Combining the inverse metric and load derivatives to estimate the full orbit remains to be done.

## Real angular orbits and pulled energy

[Orbit equilibrium](../../PlasmaLean/Design/CircularMovingOrbitEquilibrium.lean) reduces folded matrix decay to a bound at derivative order r+6 on both real angular actions. [Signed mode traces](../../PlasmaLean/Design/CircularMovingAtomTrace.lean) rotate in pairs. The [two characters](../../PlasmaLean/Design/CircularMovingOrbitDecay.lean) separate their sum and difference frequencies.

The [pulled metric](../../PlasmaLean/Design/CircularMovingShiftMetric.lean) realizes the change of variables in the volume energy. [Transported frames](../../PlasmaLean/Design/CircularMovingShiftFrame.lean) have uniform first-order angular bounds on every time derivative near zero. Derivative estimates on the full Neumann energy remain open.

## Single modes, weak loads and angular translations

[Mixed energies](../../PlasmaLean/Design/CircularMovingMixedEnergy.lean) are bounded by a constant times the geometric mean of the two frequency weights. [The weak load estimate](../../PlasmaLean/Design/CircularMovingWeakCrossUniform.lean) applies to compactly supported twice differentiable tests and is uniform under a first derivative bound on the normal cross field.

[Simultaneous translations](../../PlasmaLean/Design/CircularMovingShiftDomains.lean) realize independent angular velocities on the two faces by a smooth ambient action. The action preserves the three vacuum domains. A quantitative estimate on derivatives of the translated energy is still needed for the decay between separated frequencies.

## Two-sided control of the total energy

[The upper estimate](../../PlasmaLean/Design/CircularMovingPolynomialUpper.lean) complements polynomial coercivity with the reverse inequality for every real finite Fourier pair and every compatible shape derivative. [Three scalar lifts](../../PlasmaLean/Design/CircularMovingCrossLift.lean) realize the components of the normal cross field times the height. The [flux decomposition](../../PlasmaLean/Design/CircularMovingCrossWork.lean) and [Gauss estimates](../../PlasmaLean/Design/CircularMovingCrossGauss.lean) bound each of four boundary work terms by one eighth of the total energy plus a uniform multiple of the half-order mass.

This comparison is independent of the cutoff and includes constant heights. It does not give the decay between widely separated frequencies needed for Cartesian equilibrium.

## Cartesian traces at the pressure order

[Weighted convolution](../../PlasmaLean/Design/CircularMovingAlgebraConvolution.lean) gives closure under products at each order at least four. [Bounded multiplication](../../PlasmaLean/Design/CircularMovingSpectralAlgebra.lean) follows by applying the closed graph theorem to the multiplication operators. The [vector product](../../PlasmaLean/Design/CircularMovingSpectralTrace.lean) uses three Cartesian components and realizes their pointwise inner product in the scalar row space.

[Cartesian equilibrium](../../PlasmaLean/Design/CircularMovingCartesianEquilibrium.lean) fixes both trace products from the order alone. Construction and differentiability of the actual boundary fields, the energy matrix decay and the geometric and control hypotheses still require proof.

## Equilibrium from spectral energy decay

[Spectral equilibrium](../../PlasmaLean/Design/CircularMovingSpectralEquilibrium.lean) specializes the two row spaces to order r at least five and the heights to order r+1. [Smooth test inversion](../../PlasmaLean/Design/CircularMovingSpectralInversion.lean) and [rapid decay](../../PlasmaLean/Design/CircularMovingSpectralDecay.lean) give test coverage. [Convolution](../../PlasmaLean/Design/CircularMovingSpectralConvolution.lean) and [smooth multipliers](../../PlasmaLean/Design/CircularMovingSmoothMultiplier.lean) handle all four jump and area weights using only the assumed surface regularity.

The remaining matrix estimate concerns the actual scaled total energy of pairs of single modes. The theorem still takes this decay, compatible vector trace products, the vacuum family and its first variations, and the geometric and control data as inputs. Its conclusion is stress equilibrium off the winding tubes.

## Separate surface spaces and coefficient recovery

The [product trials](../../PlasmaLean/Design/CircularMovingPairTrials.lean) are nested, finite-dimensional and dense in the displacement space with the maximum norm. The squared joint norm lies between the squared maximum norm and twice that value. These comparisons supply all three trial norm estimates.

[Coefficient recovery](../../PlasmaLean/Design/CircularMovingSpectralRecovery.lean) gives injectivity at order four and above. [Synthesized loads](../../PlasmaLean/Design/CircularMovingSpectralLoads.lean) have weighted mass bounded by the squared sequence norm, with equality on symmetric sets after restricting the sequence to the set. Applying this to the physical rows still requires control of the area multiplier.

## The Hilbert scale and its angular traces

[Spectral trials](../../PlasmaLean/Design/CircularMovingSpectralTrials.lean) realize both surfaces in a single normalized Hilbert space. Finite trials have the exact weighted norms at two adjacent orders. The inclusion losing one derivative is compact and injective. [Fourier synthesis](../../PlasmaLean/Design/CircularMovingSynthesisSmooth.lean) produces classical traces of order m whenever the spectral order is at least m + 4.

The derivative estimate still needs matrix decay and weighted area loads. Applying it to the physical problem also requires identifying the separate surface spaces and constructing the moving vacuum fields.

## Real trial coordinates and pressure loads

[Real Fourier trials](../../PlasmaLean/Design/CircularMovingRealTrials.lean) use symmetric finite sets of frequencies on both surfaces. The [real coefficient transform](../../PlasmaLean/Design/CircularMovingRealModes.lean) preserves every even weighted squared norm, including the zero mode. Counting signs and surfaces gives at most eight coordinates at each folded frequency.

The derivative criterion now derives half-order coercivity directly from the physical energy formula and the shape derivatives. [The load identities](../../PlasmaLean/Design/CircularMovingDataMass.lean) reduce its load requirement to uniform partial sums of squared weighted coefficients of the two area densities. The trial realization, norm comparisons, matrix decay and these partial sum bounds still require proof in the physical spaces.

## Uniform half-order coercivity on both curved faces

[Polynomial coercivity](../../PlasmaLean/Design/CircularMovingPolynomialCoercivity.lean) now bounds the sum of the squared half-order Fourier norms of two real trigonometric heights by a fixed multiple of their total energy. This holds for every harmonic shape derivative satisfying the trace and finiteness conditions. The constant depends on the nested faces and is uniform in the two finite frequency sets.

[The angular identities](../../PlasmaLean/Design/CircularMovingPolynomialTest.lean) pair each derivative with the corresponding imaginary frequency multiplier divided by the frequency size. The resulting integral equals the squared half-order norm of that test times the angular cell area. The curved lift bound therefore controls each of the two directional contributions. [The mass bound](../../PlasmaLean/Design/CircularMovingPolynomialMass.lean) includes constant modes. Constructing the physical shape derivatives and verifying the translated energy and load hypotheses remain open.

## Uniform lifts on curved faces

[The curved lift theorem](../../PlasmaLean/Design/CircularMovingFrameLift.lean) gives a uniform bound for every real projection of a finite complex Fourier polynomial with projection norm at most one. The constant depends on the two disjoint faces and the chosen angular direction. It controls both Dirichlet integrals and the lower-order remainder by the squared half-order Fourier norm, independently of the number of modes.

[The physical extension](../../PlasmaLean/Design/CircularMovingTubeDirichlet.lean) has compact support and vanishes on the other face. The proof uses a two-sided normal chart, its inverse differential bound, the product rule for the inverse frame and the normalized cylinder integral. To apply this to half-order coercivity the test pairings and the displacement mass must also be matched to the Fourier coefficients.

## Smooth two-sided extensions of Fourier sums

[The two-sided collar](../../PlasmaLean/Design/CircularMovingFlatCollar.lean) extends any finite Fourier polynomial by a smooth periodic function supported in an arbitrarily thin radial interval. The integral of the normalized slice energy, including the radial derivative and both angular derivatives, is bounded by a constant depending only on the chosen cutoff times the squared half-order Fourier norm. Parseval eliminates cross terms before integration in the radial variable.

[The real cell identities](../../PlasmaLean/Design/CircularMovingFacePolyCell.lean) track the factor from the unnormalized angular measure. The curved collar still requires quantitative control of the chart, multiplication by the inverse frame and localization away from the other face.

## Dual tests and the half-order energy bound

[The two-face estimate](../../PlasmaLean/Design/CircularMovingDualCoercivity.lean) controls the sum of the two squared half-order Fourier norms by 114 times the sum of the test constants times total energy. The dual coefficients multiply each displacement coefficient by one component of frequency divided by one plus the sum of the absolute frequencies. The assumptions specify the mass bound, angular test pairings and costs of lifting those tests to compactly supported functions on the two sides.

[Scaling a single cutoff](../../PlasmaLean/Design/CircularMovingCollarProfile.lean) by the frequency size gives exactly linear growth of the flat collar cost and inverse growth of the support radius. Uniformity for mode sums and passage to curved physical collars remain separate steps.

## Control of angular derivatives by magnetic energy

[Inverting the frame](../../PlasmaLean/Design/CircularMovingFrameInverse.lean) gives smooth periodic coefficients for a constant angular direction. The two linearized fluxes recover the corresponding height derivative up to a term involving the height itself. [Testing this identity](../../PlasmaLean/Design/CircularMovingAngularBound.lean) bounds the squared pairing by three times total energy times the sum of the two extension energies and the area norm squared of the remainder test.

The annular test vanishes on the other face. The exterior test has compact support. [The flux estimates](../../PlasmaLean/Design/CircularMovingFluxEnergy.lean) follow from Gauss and the integral Cauchy inequality. The next task is to construct dual Fourier tests and prove a uniform half-order bound on their extension costs.

## Matrix decay from translated energy operators

[The operator estimate](../../PlasmaLean/Design/CircularMovingOperatorDecay.lean) uses two local translation families of continuous bilinear forms on data of half-order size. If the families act on the selected modes by the expected difference characters, differentiability through order n plus one in operator norm gives matrix decay of order n with a uniform constant. The extra derivative absorbs the ratio between the geometric mean and the smaller of the two frequency sizes.

[Translated energy forms](../../PlasmaLean/Design/CircularMovingTranslatedEnergy.lean) obtained by inverting a bounded operator at a regular base point have the required differentiability when the operator and load maps do. Physical application requires a family on fixed energy spaces with the stated covariance, differentiability and mode norms.

## Fourier estimates for the derivative tests

[The Fourier derivative criterion](../../PlasmaLean/Design/CircularMovingFourierBounds.lean) uses weights of order s minus one half. Half-order coercivity controls the differentiated energy. Norm comparisons and weighted load summability give the strong-norm test bound. With bounded frequency multiplicity, decay of order s plus four away from the diagonal, times the smaller frequency size, gives a uniform bound on the commutator. The fourth-power tail is summable on the two-dimensional lattice.

[Simultaneous translations](../../PlasmaLean/Design/CircularMovingFrequencyTranslation.lean) of complex modes give the required decay if the untranslated entry and both pure coordinate derivatives of order s plus four obey the same order-one bound. [Folding the frequencies](../../PlasmaLean/Design/CircularMovingFrequencyReal.lean) by coordinatewise absolute value handles real combinations with uniformly bounded coefficient mass. The physical matrix and the required uniform estimates remain to be constructed.

## Derivative tests for the Galerkin bound

[The derivative criterion](../../PlasmaLean/Design/CircularMovingDerivativeEquilibrium.lean) tests the finite equations with a twice-applied weight. Coercivity on the weighted displacement, a lower-order commutator error and a bound on the weighted load imply the strong trial estimate. [Pressure interpolation](../../PlasmaLean/Design/CircularMovingPressureInterpolation.lean) uses compact inclusion, symmetry of the area pairing on included displacements and separation to absorb the lower-order term.

[The finite matrix identity](../../PlasmaLean/Design/CircularMovingDoubleCommutator.lean) gives the error as a quadratic form with squared differences of weights. A uniform bound on normalized absolute row sums suffices. The physical coercivity, commutator and load bounds still need verification for a concrete trial family.

## Galerkin criterion for pressure regularity

[The Galerkin equilibrium theorem](../../PlasmaLean/Design/CircularMovingGalerkinEquilibrium.lean) uses nested finite-dimensional trial spaces with dense union in the product of two Hilbert displacement spaces. For each fixed pressure load the finite-dimensional equations have unique solutions. A bound independent of the trial dimension in the displacement norm gives a weak cluster limit. Continuity of the area tests and density identify the limiting solution, and the energy Cauchy condition then gives strong convergence in energy.

The required bound concerns the higher displacement norm. The magnetic energy estimate alone does not provide it. A physical application also needs compact inclusion into the pressure row spaces, preservation under the jump multiplier and the moving trace construction.

## Compact inclusion and the pressure multiplier

[The compact inclusion theorem](../../PlasmaLean/Design/CircularMovingCompactEquilibrium.lean) derives finite-rank approximation of the pressure shift if each displacement space embeds compactly into its Hilbert pressure space and multiplication by the normal jump preserves that space. The closed graph theorem gives boundedness of this multiplication from point evaluations. Projecting onto the span of a finite net gives the approximations on each face, which combine for the product norm. The inclusions also transfer smooth test coverage to both row spaces.

These are sufficient conditions on the spaces. Their verification for a concrete moving-domain construction and the regularity of the weak solutions are still open.

## Energy of the shifted pressure operator

[The magnetic energy identity](../../PlasmaLean/Design/CircularMovingMagneticEnergy.lean) includes the core, the annulus and the full exterior. Subtracting the multiplier by one minus the normal jump on each face gives the negative of the three magnetic energies and two squared displacement norms, all times the common positive scale. [Positivity and the load estimate](../../PlasmaLean/Design/CircularMovingPressureEnergy.lean) give a weak solution in the Hilbert completion by the variational argument.

[The variational equilibrium theorem](../../PlasmaLean/Design/CircularMovingVariationalEquilibrium.lean) reduces the pressure estimates to finite-rank approximation of that multiplier and regularity of energy limits against all fixed tests. Both properties remain to be established in the physical spaces. Construction of the moving vacuum traces and their derivatives remains separate.

## Frozen pressure modes and the variational criterion

[The half-space calculation](../../PlasmaLean/Design/CircularMovingHalfSpace.lean) constructs decaying harmonic modes and computes the negative pressure multiplier for constant fields on a tangent plane. This leaves the errors from curvature, variable coefficients and interactions between distinct boundaries to estimate.

[The energy criterion](../../PlasmaLean/Design/CircularMovingEnergyShift.lean) constructs a weak solution in the closure of the displacement image. If an approximable shift gives a nonzero scalar multiple of a Hilbert inner product, loads are bounded in that norm and weak solutions lift to the displacement space, the shifted operator is invertible. Both signs are allowed. The physical energy representation and regularity step still need proof.

[A scalar function algebra](../../PlasmaLean/Design/CircularMovingAlgebraTrace.lean) supplies vector traces by taking three copies. Continuous functions on the angular torus give an example covering smooth periodic tests and representing both reference fields. This example does not establish moving-domain differentiability.

## Tests for the surface pressure pairing

[Smooth periodic tests](../../PlasmaLean/Design/CircularMovingPairingTest.lean) separate continuous periodic rows on an embedded face. At a point where the row is nonzero, pull an ambient smooth bump back to the surface, avoiding the compact image of points with opposite or zero sign. Multiplication by the row value at the chosen point gives a nonnegative area integrand which is positive there.

[The paired equilibrium theorem](../../PlasmaLean/Design/CircularMovingPairedEquilibrium.lean) uses the sum of the two surface integrals scaled by the field normalization. It derives injectivity and separation when the linear displacement labels and evaluated pressure rows are faithful, continuous and periodic and each represents every smooth periodic test. The trace spaces and physical pressure estimates still require construction.

## Pressure responses from control derivatives

[The control equilibrium theorem](../../PlasmaLean/Design/CircularMovingControlPressure.lean) derives the longitude, linked-loop and dipole pressure identities from derivatives of normalized magnetic traces on fixed faces. Differentiating the zero normal component along a dipole path gives the boundary condition for the finite-energy harmonic correction. The weak adjoint identity then converts its pressure response into the energy pairing.

This route requires a classical harmonic field for each dipole variation. The earlier weak theorem stays available when only energy data are known. Constructing the trace families and proving the specified derivatives and pressure estimates remain open.

## Index zero from analytic estimates

[The pressure estimates](../../PlasmaLean/Design/CircularMovingPressureEstimates.lean) give two routes to Fredholm index zero. The first writes the shape operator as an invertible operator plus a norm limit of finite rank maps. The second uses two approximate inverses. A power of the left error must be compact, and the transpose of a power of the right error must give functions in the displacement space under the area pairing. The left estimate gives closed range and finite kernel. Symmetry and regularity of the annihilators then identify the dimension of the cokernel.

[The equilibrium theorem](../../PlasmaLean/Design/CircularMovingEstimatedEquilibrium.lean) accepts either route. The [proposed principal symbol](../../PlasmaLean/Design/CircularMovingPressureSymbol.lean) has magnitude bounded below by a positive multiple of the tangent frequency on a compact angular cell. Identification with the physical operator and verification of either analytic criterion are still open.

## Equilibrium on the complement of the conductor tubes

[The finite winding theorem](../../PlasmaLean/Design/CircularMovingTraceEquilibrium.lean) now concludes distributional magnetic and stress balance everywhere off the closed conductor tubes. The volume field is vacuum there, decays cubically and agrees with the order-zero jet on the observation set. The physical exterior field is this volume field plus the gradient of a decaying harmonic potential.

[Local realization](../../PlasmaLean/Design/CircularMovingTraceBalance.lean) requires nested moving domains, tangent vacuum fields and matching magnetic traces for nearby vacuum inputs. The vacuum equations are only required in each open region, with C¹ extensions to evaluate the boundary values. The pressure jumps follow from the pressure solve. [The energy calculation](../../PlasmaLean/Design/CircularMovingMultiplierSolve.lean) verifies local uniqueness and differentiability for differentiable coefficient and data families. It does not yet construct the required classical traces or establish the Fredholm hypotheses.

## Pointwise pressure equations from the moving magnetic traces

[The cancelling construction](../../PlasmaLean/Design/CircularMovingBaseJumpStack.lean) retains both pointwise pressure jumps at zero exterior pressure. [The trace residual](../../PlasmaLean/Design/CircularMovingTraceProduct.lean) is the difference of the outer and inner squared field norms divided by two, minus the prescribed jump in units of the common field scale squared. A bounded trace product and continuously differentiable magnetic traces give a continuously differentiable residual. The reference jumps give its base zero.

[The moving-point derivative](../../PlasmaLean/Design/CircularMovingShapeCalculus.lean) includes the effect of the inward normal displacement. [The finite winding theorem](../../PlasmaLean/Design/CircularMovingTracePressure.lean) derives the two derivative rows and returns both pointwise jump laws. It requires moving field families realizing the stated variations, the response pairings and the Fredholm hypotheses. The trace assumptions alone do not impose the vacuum equations and tangency at the perturbed configurations.

## Testing pressure with weak dipole corrections

[The shell row theorem](../../PlasmaLean/Design/CircularMovingRowPressure.lean) takes the outer displacement to be zero when varying the inner face alone. The exterior field variation then vanishes on the boundary by a truncated energy argument. The paired outer pressure row gives the negative of the intermediate response after a change of angles. The proof still requires a regular extension of the shell derivative.

[The energy gradient theorem](../../PlasmaLean/Design/CircularMovingEnergyGradient.lean) places decaying finite-energy gradients in the closed test space by cutoffs and mollification. This allows the [weak adjoint identity](../../PlasmaLean/Design/CircularMovingWeakAdjoint.lean) to evaluate the corrected dipole response without taking a boundary trace of its weak correction. [The resulting pressure theorem](../../PlasmaLean/Design/CircularMovingWeakPressure.lean) assumes the physical derivative has this energy pairing. The classical shape fields and the nonlinear and Fredholm assumptions are still required.

## Shape fields, symmetry and the energy solution

[The shape pressure theorem](../../PlasmaLean/Design/CircularMovingShapePressure.lean) uses three harmonic shape fields and four linearized tangency conditions. The area pairing and pressure rows imply symmetry by Green reciprocity. The row tested in marked shell angles is separate from the pressure row paired in exterior angles. [The adjoint identity](../../PlasmaLean/Design/CircularMovingAdjointTest.lean) evaluates a corrected dipole against a displacement as μ/4 times the Newton mass times the outer shape field dotted with the dipole moment. The proof uses a classical correction when available. The pressure theorem takes the adjoint response directly.

A compactly supported curl lifts the differentiated displacement weight. Orthogonal projection then gives the unique energy solution in the closed gradient space for [displacement](../../PlasmaLean/Design/CircularMovingTransportNeumann.lean) and [dipole](../../PlasmaLean/Design/CircularMovingWeakDipole.lean) data. [Differentiability in energy](../../PlasmaLean/Design/CircularMovingWeakVariation.lean) is conditional on differentiable perturbations with the stated first variation. Trace regularity, the physical derivative formulas and the Fredholm hypotheses still need proof.

## Removing the auxiliary Neumann problem

[The interior Green identity](../../PlasmaLean/Design/CircularMovingInteriorGreen.lean) writes the gradient as a double layer plus a single layer whose density has integral zero. [Integration by parts in the angles](../../PlasmaLean/Design/CircularMovingCharge.lean) converts the second term to a continuous dipole density. Resolving the resulting vector into [three coordinate frames](../../PlasmaLean/Design/CircularMovingMomentFrames.lean) allows the density to vanish without choosing a direction at its zeros.

[The incident layer](../../PlasmaLean/Design/CircularMovingIncidentLayer.lean) now supplies both jet membership and the representation used in the pressure proof. The enclosing surface requires no exterior Neumann solve. The plasma face still requires one. The shape derivative, Fredholm conditions and physical pressure equation remain to be justified.

## The incident field of the pressure stack

[The stack theorem](../../PlasmaLean/Design/CircularMovingStackIncident.lean) retains the zero poloidal period under reparametrization, chooses a farther sheet with exponent-three winding, and supplies the incident field H and its finite-energy harmonic correction. The compact observation region contains the closed plasma core in its interior and leaves room for a wall.

[The incident jet](../../PlasmaLean/Design/CircularMovingVacuumJet.lean) belongs to the closed span of loop jets for every finite order. Thus one can use the actual jet as the reference input to the pressure theorem. Membership alone does not prove the nonlinear pressure equation or its Fredholm hypotheses.

## Recovering the vacuum collar from two surface currents

[The exterior theorem](../../PlasmaLean/Design/CircularMovingSheetExterior.lean) starts with a vacuum field B tangent to the two faces of a shell. Write H for the field of the farther sheet and G for the field of the nearer sheet, using the inward normal on each. The [reconstruction formula](../../PlasmaLean/Design/CircularMovingSheetSplit.lean) gives B = H − G in the open collar. The sign comes from the opposite orientations of the two boundary components. The regularized Newton kernel has total mass 4π.

The identity allows us to glue B − H near the inner face to −G outside. This avoids evaluating a singular integral on its own sheet. For a positive-radius inner face in the specified tube, zero poloidal period of B gives a [normalized harmonic potential](../../PlasmaLean/Design/CircularStackLongitudeDecaySide.lean) on the closed exterior with square-integrable gradient. The gradient equals B − H on the face. This supplies the exterior field at the reference configuration. Solvability and differentiation of the moving pressure problem remain separate requirements.

## Removing the solid chart from the pressure theorem

[The vacuum pressure theorem](../../PlasmaLean/Design/CircularMovingVacuumPressure.lean) needs an incident vacuum field near the closed enclosing core. The meridional circulation vanishes by the divergence theorem. Subtracting the linked circle with current chosen from the boundary longitude leaves an exact surface trace. [Gluing the collar primitive](../../PlasmaLean/Design/CircularMovingGlueGlobal.lean) then gives a potential near the closed core, so the layer construction requires no solid chart.

[The nested construction](../../PlasmaLean/Design/CircularMovingLayerRoom.lean) places an enclosing torus between the observation region and the temporary sheet. The physical incident field, exterior Neumann solvability, moving pressure operator and response identities remain inputs. Persistence after coil correction is still open.

## From a vacuum field to an incident dipole layer

[The pressure theorem](../../PlasmaLean/Design/CircularMovingChartPressure.lean) now takes the jet of an incident vacuum field. It uses a regular periodic solid chart, an enclosing torus and Neumann solvability. [The layer construction](../../PlasmaLean/Design/CircularMovingGradientLayer.lean) subtracts the two boundary formulas and differentiates the result. The auxiliary tangent fields used to orient an analytic torus have no physical role. Chart existence, the physical incident field and the moving boundary hypotheses remain open.

## Neumann solvability at the regularity of the kernel

[The new endpoint](../../PlasmaLean/Design/CircularMovingKernelPressure.lean) assumes solvability for twice continuously differentiable periodic data. [The kernel proof](../../PlasmaLean/Design/CircularMovingKernelTest.lean) uses a single differentiated weight for each kernel displacement. The dipole pressure pairing is required for every kernel element and correction. The layer formula, physical response, Fredholm and boundary problem hypotheses remain.

## Exterior recovery from finite energy Neumann solutions

[The representation](../../PlasmaLean/Design/CircularMovingNewtonRepresentation.lean) follows from the Green identity, the scaled source and its limit. [The pressure theorem](../../PlasmaLean/Design/CircularMovingNeumannPressure.lean) now uses exterior Neumann solutions in place of a recovery axiom. Its extension regularity for all continuously differentiable data is a strong assumption. The physical operator, incident layer, Neumann existence and pressure responses remain to be constructed.

## Exterior reciprocity for corrected dipoles

[The corrected pairing](../../PlasmaLean/Design/CircularStackReciprocalPair.lean) is a consequence of the exterior divergence theorem applied with a cutoff depending on the potentials. [The source identity](../../PlasmaLean/Design/CircularMovingPotential.lean) allows integrable divergence. [The regularization](../../PlasmaLean/Design/CircularMovingNewton.lean) gives a kernel with explicit Laplacian. The limit at the source and its derivative still require proof.

## From pointwise layers to coil jets

[The layer theorem](../../PlasmaLean/Design/CircularMovingLayerDipole.lean) derives smoothness and uniform derivative identities on the observation set from a pointwise formula on its open neighborhood. [The pressure theorem](../../PlasmaLean/Design/CircularMovingLayerPressure.lean) extends the labels by all admissible frames with zero added measure. The temporary sheet still needs the pointwise representation. The physical operator and response assumptions remain.

## Detecting pressure obstructions on an open patch

[The exterior proof](../../PlasmaLean/Design/CircularMovingExterior.lean) propagates vanishing of a vacuum field from an open patch outside the observation region to the entire exterior and then to the surface along normal rays. [The resulting pressure theorem](../../PlasmaLean/Design/CircularMovingExteriorPressure.lean) uses this route in place of interior matching. Its recovery identity, layer, operator and physical response data remain assumptions.

## Annular pressure correction and harmonic matching

[The pressure theorem](../../PlasmaLean/Design/CircularMovingAnnularPressure.lean) derives the annular geometry and the pairing in the two charts. [The energy proof](../../PlasmaLean/Design/CircularStackEnergyMatch.lean) truncates the scalar potential near zero so decay makes the test compactly supported. Matching cancels the surface term, forcing the interior gradient to vanish. Existence of matched solutions for annihilating densities, the incident layer, physical response and operator assumptions are still required.

## An observation region between the wall and the sheet

[The observation theorem](../../PlasmaLean/Design/CircularMovingObservation.lean) at zero exterior pressure retains the exterior field of the equilibrium. It chooses a temporary sheet and an intermediate torus, then restricts the wall neighborhood to the intermediate core. [The equilibrium construction](../../PlasmaLean/Design/CircularMovingCoercive.lean) now keeps the closed plasma core in the open unit tube. The intermediate closed core stays there too, so the linked circle is admissible.

## Testing the pressure obstruction with actual dipoles

[The surface calculation](../../PlasmaLean/Design/CircularMovingDipoleStack.lean) uses the speed times the area Jacobian and distinguishes the intermediate and exterior windings on the same surface. [The conditional pressure theorem](../../PlasmaLean/Design/CircularStackSmoothDipole.lean) tests the dipole responses and one linked response. Periodic integration by parts supplies a mean-zero density. Remaining inputs include the Green identities, physical variation formulas, Fredholm and differentiability hypotheses, and the incident layer representation.

## A magnetic termination beyond the conducting wall

[The theorem](../../PlasmaLean/Design/CircularMovingTermination.lean) chooses the farther torus first, then restricts the wall neighborhood to its open core. The wall shell inclusion controls the entire closed wall core. The two retained frequencies can have different positive constants. The result keeps the energy estimates for the inner wall and concerns the original collar field. Persistence after coil correction remains open.

## Two analytic interior tori in the cancelling equilibrium

[The strengthened wall theorem](../../PlasmaLean/Design/CircularMovingCoercive.lean) retains two strictly nested analytic magnetic tori in the core. Both are field tori of the piecewise equilibrium for every choice of the field outside the core. [The interior construction](../../PlasmaLean/Design/CircularMovingInterior.lean) retains arbitrarily small section curves of the same polynomial seed. [The nesting argument](../../PlasmaLean/Design/CircularMovingInteriorPair.lean) places a further torus inside the smaller of the original two seed surfaces.

The result applies before any coil correction that changes the field in the core. Persistence under such a correction requires additional estimates.

## Exact cancellation with two-interface wall coercivity

[The wall theorem](../../PlasmaLean/Design/CircularMovingCoercive.lean) applies the coercivity argument to exact cancellation for every prescribed P > Q > 0 at zero exterior pressure. The first face is fixed before the requested wall tolerance. The second face and the wall may vary. The energy conclusion concerns compatible smooth paths with fixed wall and the specified flux constraints. The curved and coercive stack predicates each quantify their own exterior witness.

[The strengthened equilibrium](../../PlasmaLean/Design/CircularMovingCancellation.lean) permits restricting the middle domain to any open neighborhood of the first interface. [The return statement](../../PlasmaLean/Design/CircularMovingReturn.lean) exports strict nesting, disjointness, the middle field torus, a marked seed and retained frequencies. Realization with finitely many exterior coils remains separate.

## Exact exterior period cancellation for prescribed pressure levels

[The construction](../../PlasmaLean/Design/CircularMovingCancellation.lean) gives an arbitrarily large field scale, a nonzero middle period with current magnitude below any prescribed positive tolerance and an exactly vanishing exterior meridional period. The result applies to every prescribed P > Q > H, including H = 0. The outer field lives in a vacuum collar. The proof does not supply finite coils or a stability theorem for this family.

[Physical control](../../PlasmaLean/Design/CircularMovingPhysicalControl.lean) supplies the common coefficient strip and bound after selecting the divisor cutoff. [The comparison estimates](../../PlasmaLean/Design/CircularMovingMetricBudget.lean) then fix all costs before the pressure scale is selected. The pressure selection retains the same inverse estimate and the final period matching uses that very family.

## Common central lifts and travel charts

[The strengthened branch](../../PlasmaLean/Design/CircularMovingCenterTrace.lean) retains the first angular inverse with complex derivative bounded by two. [The exact phase formula](../../PlasmaLean/Design/CircularMovingCenterFormula.lean) and [central lift theorem](../../PlasmaLean/Design/CircularMovingCenterControl.lean) turn this into a common strip and derivative bound for the central graph, independently of real translations.

[The travel chart theorem](../../PlasmaLean/Design/CircularMovingFlowSection.lean) works on compact central launch sets for times of absolute value at most π and all sufficiently close vacuum fields. The return map at 2π requires its own estimates. The physical selection still needs to carry these data through to the comparison.

## Finite flow intervals and coefficient control from travel charts

[The finite interval theorem](../../PlasmaLean/Design/CircularMovingFlowFinite.lean) doubles the permitted travel time, with loss of complex radius controlled by the prescribed duration and the speed and step bounds. The short step hypotheses must hold along the reference trajectory.

[The pinned family theorem](../../PlasmaLean/Design/CircularMovingPinnedControl.lean) controls all six complex coefficients from uniform chart clearance, chart and pinned bounds, bounded frequency, real agreement, marked seeds and a central determinant upper bound. [The abstract sweep criterion](../../PlasmaLean/Design/CircularMovingControlledSweepAchieved.lean) supplies an achieved comparison window under the corresponding sweep and central real estimates. Establishing common input bounds for the actual pressure family remains open.

## Uniform short flows and complex sweep neighborhoods

[The short flow theorem](../../PlasmaLean/Design/CircularMovingFlowShort.lean) selects the radius, displacement bound and field tolerance uniformly on compact input sets mapping into the half collar with positive reference angular speed. [The transport argument](../../PlasmaLean/Design/CircularMovingFlowMatch.lean) identifies the analytic step along real solution curves staying inside the ball.

[The sweep domain](../../PlasmaLean/Design/CircularMovingBoundedSweep.lean) uses a common strip, slope bound, frequency bound and travel chart clearance. [The sweep estimate](../../PlasmaLean/Design/CircularMovingSweep.lean) exposes its norm and frequency Lipschitz constant. Extending the local step across a full turn and proving common chart and launch bounds remain necessary in this approach.

## Six complex coefficient estimates suffice for cancellation

[The new reduction](../../PlasmaLean/Design/CircularMovingControlledReturn.lean) provides six coefficient estimates for the actual selected family at some positive width and finite bound. To infer exact cancellation it suffices to obtain them at the preassigned width and bound on any smaller positive frequency window. [The estimates](../../PlasmaLean/Design/CircularMovingControlledData.lean) concern a, b, c, e and the two derivatives of the marked potential. Each norm and each Lipschitz constant in frequency uses the same bound.

[The controlled window theorem](../../PlasmaLean/Design/CircularMovingControlledAchieved.lean) chooses the complex margin and output strip before the family is selected. Uniform input bounds as the pressure scale varies remain open.

## Real comparison bounds before the pressure scale

[The physical theorem](../../PlasmaLean/Design/CircularMovingRealReturn.lean) now selects the same ρ, B and r for the attained window and the cancellation implication before choosing the divisor cutoff or pressure scale. The central relabeling and both winding speed floors are retained. [The real estimates](../../PlasmaLean/Design/CircularMovingRealCentral.lean) control the discriminant by the second angular speed. Nearby frequencies retain half the lower bound and the upper bound plus one on a possibly smaller window.

[Common launches](../../PlasmaLean/Design/CircularMovingCommonLaunchBranch.lean) also follow under quantitative complex patch and central extension hypotheses. Four analytic constants in the physical theorem still depend on the chosen field. Exact cancellation remains conditional.

## Common rotation strips and vacuum extension estimates

[The rotation theorem](../../PlasmaLean/Design/CircularMovingCommonSixFamily.lean) chooses strip width and slope control before the return map and rotation vary. It requires a common complex patch, a central complex lift with slope control, a signed twist bound and the real hypotheses. The frequency neighborhood may shrink.

[The collar estimate](../../PlasmaLean/Design/CircularMovingCommonField.lean) extends the difference of two vacuum fields from a real collar of width δ to complex balls of radius δ/2000 about every point in the half collar. The real bound u²N becomes 2u²N. The underlying [harmonic estimate](../../PlasmaLean/Design/CircularMovingHarmonicVector.lean) uses Taylor coefficients on balls. Uniform control of the return charts, central lifts and induced coefficients across pressure scales is still needed for exact cancellation.

## A common central radius before scaling

[The radius construction](../../PlasmaLean/Design/CircularMovingRadius.lean) preserves the radius supplied by the total jump solver. [The strengthened comparison theorem](../../PlasmaLean/Design/CircularMovingComparisonReturn.lean) chooses this radius, the collar width and the normalized vacuum deviation constant before the comparison data and scale. This removes a quantifier obstruction for the central graph. Uniform analytic estimates for the moving family remain open.

## Attained and prescribed comparison windows

[The comparison return construction](../../PlasmaLean/Design/CircularMovingComparisonReturn.lean) gives an [achieved window](../../PlasmaLean/Design/CircularMovingAchieved.lean) for the selected pressure family and an implication from a window fixed before the amplitude to exact cancellation. [The parameter choice](../../PlasmaLean/Design/CircularMovingChooseWindow.lean) verifies the complex tube without further geometric hypotheses once those bounds hold. The obtained constants may still deteriorate with the amplitude, so the implication cannot yet be applied unconditionally.

## Complex tube estimates for the pressure iteration

[The full tube theorem](../../PlasmaLean/Design/CircularMovingFullTube.lean) supplies joint regularity, periodicity, the real identities and quantitative bounds for the Newton iteration. [The compact neighborhood](../../PlasmaLean/Design/CircularMovingSample.lean) controls perturbed momentum and Jacobian values. [Narrowing the strip](../../PlasmaLean/Design/CircularMovingNarrow.lean) keeps the discriminants positive in real part. Choosing the constants compatibly with the physical strip and maintaining control across scales remain open.

## Holomorphic data for the physical return family

[The periodic return theorem](../../PlasmaLean/Design/CircularMovingPeriodicReturn.lean) constructs marked physical shells and their common periodic data. [The integration proof](../../PlasmaLean/Design/CircularMovingPeriodicLaunch.lean) uses compact central travel, analytic sweep estimates and the real field potential. The achieved strip width and Lipschitz constant may depend on scale. A uniform comparison window and the full tube estimates are still required for exact cancellation.

## A common strip for the field and metric data

[Complex flow charts](../../PlasmaLean/Design/CircularMovingTravelChart.lean) are obtained at a fixed scale from vacuum travel on a compact set. [The angular components](../../PlasmaLean/Design/CircularMovingCovector.lean) use the differential of the same complex sweep. [The common strip theorem](../../PlasmaLean/Design/CircularMovingPeriodicData.lean) extends all six quantities once the local agreements and Lipschitz bounds hold. The selected family still needs to be inserted, and the strip width and constants need control across scales.

## Uniform coefficient bounds and local sweep estimates

[The uniform return construction](../../PlasmaLean/Design/CircularMovingUniformReturn.lean) reduces the pressure step to [UniformWindow](../../PlasmaLean/Design/CircularMovingUniform.lean). The twist average, compactness of the coefficient range and scalar iteration margins follow in Lean. [Local sweep estimates](../../PlasmaLean/Design/CircularMovingSweepGuard.lean) give analytic metric coefficients near a real fundamental box from common complex charts. Passing to a uniform periodic strip, controlling the momentum, supplying the charts uniformly across scale and verifying the complex tube remain open.

## Comparing marked metrics on compact sets

[The real metric bounds](../../PlasmaLean/Design/CircularMovingReal.lean) give explicit curvature and momentum margins and a metric sheet constructor. [Complex straightening](../../PlasmaLean/Design/CircularMovingStraight.lean) propagates the marked identities from the real torus. [The comparison theorem](../../PlasmaLean/Design/CircularMovingCompare.lean) uses compact containment and Lipschitz control of the metric and the angular momentum. Those uniform inputs, the mean and the full complex tube estimates still need to be supplied together for the selected family.

## Choosing the divisor bound before the Newton cost

[The tuned return theorem](../../PlasmaLean/Design/CircularMovingTuned.lean) chooses the divisor threshold before the strip settings and the scale. [Uniform iteration costs](../../PlasmaLean/Design/CircularMovingTune.lean) apply throughout the frequency window. [AnalyticWindow](../../PlasmaLean/Design/CircularMovingWindow.lean) still requires complex extensions of the actual metrics with the stated strip, comparison, tube, curvature and momentum margins. Exact cancellation is conditional on those geometric estimates.

## Normalized strip curves for the actual physical shells

[The pinned return theorem](../../PlasmaLean/Design/CircularMovingPinned.lean) uses the physical suspension of a single family of analytic curves, with no phase matching left between the two constructions. [The strip control](../../PlasmaLean/Design/CircularMovingStripPin.lean) is pairwise Lipschitz on the retained frequencies at fixed scale. The width and bound can depend on scale. Uniform control of the induced complex metrics is still required.

## Physical shells on the retained winding set

[The physical return construction](../../PlasmaLean/Design/CircularMovingActual.lean) gives a simultaneous selection near the intermediate winding with marked traces and exterior shells converging in the first derivative. It reduces exact cancellation to MetricWindow for that selection. The central suspension is identified by [a change of phase](../../PlasmaLean/Design/CircularMovingAlign.lean). The real selection still needs comparison with the normalized analytic family to obtain the required uniform estimates.

## Central current from the winding gap

[The scale estimate](../../PlasmaLean/Design/CircularMovingLarge.lean) chooses D² equal to the remaining pressure increment in normalized units. The gap between the windings is at least half the square of the small parameter. For fixed comparison constants the resulting error is smaller than the gap at large scale. [QuadraticGeometry.prepare](../../PlasmaLean/Design/CircularMovingAuto.lean) then obtains both current margins from the central period. Uniform comparison constants for actual moving sheets remain to be constructed.

## Recovering the central graph from the two pressure traces

[The theorem](../../PlasmaLean/Design/CircularMovingDrop.lean) constructs the two original pressure traces for prescribed P > Q > H and arbitrary lower bound on scale. Passing to the inverse first label gives a derivative between one quarter and four. The convexity argument identifies the second trace with the moving solver at the centre and recovers the required relative period. ReturnGeometry still requires quantitative analytic comparisons on the retained windows and physical realization on one side. The full existence claim remains open.

## Exact exterior cancellation and a separated outer trace

[The physical theorem](../../PlasmaLean/Design/CircularMovingStack.lean) selects a separated second surface on a prescribed side and proves weak equilibrium along with the two period formulas. The hypothesis supplies the inner jump, the family of moving metrics, their physical realizations and the quantitative analytic estimates. The outer pressure jump, vacuum continuation, zero exterior period and angular gap follow together.

[The momentum bound](../../PlasmaLean/Design/CircularMovingMomentum.lean) compares the derivative and period at the first correction and sums the two remaining errors. [The separation argument](../../PlasmaLean/Design/CircularMovingSeparation.lean) uses convexity and an explicit bound on the velocity error. This result is conditional. It does not yet supply the required metric family or prove stability for the exactly cancelling equilibrium.

## Returning to zero absolute period in the metric equation

[The metric theorem](../../PlasmaLean/Design/CircularMovingMetricMatch.lean) returns graphs in the original variables. The required central graph has zero absolute period. Translating its potential by the intermediate potential changes the target to −β. The inverse translation restores the absolute period and preserves analyticity and membership in the momentum domain.

[The coefficient estimates](../../PlasmaLean/Design/CircularMovingCoefficients.lean) use exact differences of square roots for the pressure increment and its velocity. The balanced anchor removes a constant and a linear momentum term without changing the curvature. Application to the stellarator still requires a family of surfaces and uniform estimates for the three metric coefficients, the analytic tube and real momentum margins.

## Constructing the relative period graphs

[The relative-period theorem](../../PlasmaLean/Design/CircularMovingTarget.lean) obtains analytic graphs for the full retained product and selects separated windings on either side of the central pair. It requires a central graph with period −β. This offset accounts for the intermediate circulation β removed in the straight coordinates.

[The pair construction](../../PlasmaLean/Design/CircularMovingRealization.lean) derives both graphs from a common analytic iteration. [The endpoint estimates](../../PlasmaLean/Design/CircularMovingGaugePair.lean) control its initial error by interpolating Hamiltonian values and derivatives. The physical family still needs uniform endpoint estimates, analytic tube bounds, real compatibility and identification of the central graph.

## Matching with the exponent-three pressure solver

[The matching theorem](../../PlasmaLean/Design/CircularMovingMatch.lean) uses exponent three for both selected windings and subsequent barriers. [The simultaneous selection](../../PlasmaLean/Design/CircularGapTwoThree.lean) shrinks the divisor constant according to the two inverse Lipschitz bounds.

[The pair calculation](../../PlasmaLean/Design/CircularMovingPair.lean) derives the holomorphic period estimate from the prepared pressure solver, initial source bounds and compatibility with two real graphs. Convexity fixes the periods at both real slices. [The remainder bound](../../PlasmaLean/Design/CircularMovingTail.lean) sums all corrections after the first. Application to the actual moving surfaces requires constructing the solver data uniformly and identifying the central zero.

## Selecting exact current zeros by separate slope bounds

[The selection theorem](../../PlasmaLean/Design/CircularGapSeparate.lean) extends a scalar contraction in the sum and difference of the two windings. Each winding along the root curve has a Lipschitz inverse, so excluded frequencies remove a negligible fraction of each side near the central zero. This yields simultaneous retained pairs with exact cancellation.

[The application](../../PlasmaLean/Design/CircularGapPencilMatch.lean) requires a holomorphic comparison family at fixed outer winding with a quadratic remainder and convex straightened graphs at fixed surface. The proof avoids differentiating Fourier inverses in the winding. [A second comparison](../../PlasmaLean/Design/CircularMovingCritical.lean) uses a critical point of the label difference. Neither calculation supplies the required families for the moving physical surfaces. The unconditional separated equilibrium with independent traces still has residual current.

## Strict energy growth for normal motion of either sheet

[Preservation of the wall core](../../PlasmaLean/Design/CircularWallFreePath.lean) follows because the inverse image of the reference point stays in the same open component near time zero. The vacuum motion need only carry the conducting surface onto itself. [The vacuum flux identity](../../PlasmaLean/Design/CircularWallFreeFlux.lean) uses the same argument.

[The positivity proof](../../PlasmaLean/Design/CircularWallPositiveMass.lean) moves a point with nonzero speed into a periodic cell. Continuity and positive weights give a strictly positive integral. [The common wall theorem](../../PlasmaLean/Design/CircularWallCoerciveShell.lean) now concludes directly that either sheet moving normally to first order forces a positive quadratic coefficient and strict energy growth along the path. This concerns the projected vacuum minimum at zero exterior pressure in the small residual current family. It leaves motions of zero measured cost and dynamical stability open.

## Coercivity on the constructed two-interface equilibrium

[The inner estimate](../../PlasmaLean/Design/CircularWallInnerEstimate.lean) uses the actual annular flux law and bounds the loss at the neighboring surface. [The endpoint theorem](../../PlasmaLean/Design/CircularWallCoerciveShellEndpoints.lean) chooses the middle shell after the requested mass tolerance. For zero exterior pressure and every sufficiently small positive middle pressure, one can then place a magnetic wall in any allowed neighborhood. The same wall works for every compatible smooth path and every adiabatic exponent above one.

[The energy statement](../../PlasmaLean/Design/CircularWallCoerciveShell.lean) gives a quadratic coefficient at least E/2 + P, where E and P denote normalized magnetic and compression costs. The sum of weighted interface masses is at most the requested multiple of E. Growth is strict along each path with positive magnetic, compression or interface Fourier cost. The vacuum uses the projected flux class and its motion fixes the reference point and preserves the wall as a set. The total current may be arbitrarily small and remains nonzero. Arbitrary middle pressure, exact cancellation and nonlinear stability remain separate questions.

## Compactness with a moving neighboring surface

[The inner estimate](../../PlasmaLean/Design/CircularWallInnerControl.lean) separates a local bound that may depend on the fixed first gap from an estimate on a wider collar. The latter allows an arbitrary finite loss coefficient for each individual test, multiplied by the mass of the neighboring face. The finite set of low modes is chosen before the local bound and these losses.

[The proof by contradiction](../../PlasmaLean/Design/CircularWallTwinGap.lean) normalizes the inner mass to one. A uniform tail estimate keeps that mass in the limit and convergence against each continuous test removes its individual loss. Irrational winding and the finite tests exclude unit mass. Applying this criterion to the physical annulus remains a separate step.

## Outer surface control for every compatible motion

[The endpoint result](../../PlasmaLean/Design/CircularWallOuterShellEndpoints.lean) controls the outer displacement in the weighted half derivative norm. For every positive tolerance the outer weighted mass is at most that tolerance times the normalized magnetic cost. The signed surface term is bounded below by the negative of that same amount. The bound holds simultaneously for all compatible paths on the chosen wall.

[The inward tests](../../PlasmaLean/Design/CircularWallInwardCost.lean) vanish at the other interface. The cost of the cutoff may depend on the separation of the two plasma boundaries. The outer vacuum estimates and finite clock tests now yield [the spectral bound](../../PlasmaLean/Design/CircularWallSampleMass.lean). A separate argument is needed for the inner surface before concluding stability.

## A uniform bound in the vacuum field direction

[The endpoint result](../../PlasmaLean/Design/CircularWallDirectionShellEndpoints.lean) now gives the vacuum directional estimate for the same walls and physical paths as the finite Fourier bounds. The constant and upper radius are fixed before the tolerance, test family, wall and motion. The cylinder can have any height between the wall height bound and the upper radius.

[The extension argument](../../PlasmaLean/Design/CircularWallProbeCost.lean) uses a uniform lower bound on the tube differential and an upper bound on its Jacobian. Pulling back the two real gradient probes costs at most a fixed multiple of the cylinder first derivative budget. The projection controls their action without a trace of the vacuum response. The direction on the plasma side and the inner interface estimates remain open.

## Uniform finite Fourier tests on a thin vacuum shell

[The endpoint result](../../PlasmaLean/Design/CircularWallSampleShellEndpoints.lean) allows a prescribed finite set of outer Fourier modes and an arbitrary positive tolerance. One wall works for all compatible paths. The squared response of each directional test and of the weighted mean is at most the tolerance times the normalized projected vacuum energy.

[The proof](../../PlasmaLean/Design/CircularWallSampling.lean) extends the real and imaginary parts of Fourier waves and uses the closed angular form for the mean. The surface has zero volume, so each fixed test has arbitrarily small squared integral throughout a sufficiently small vacuum neighborhood. The same functional satisfies Parseval and the weighted Cauchy estimate. Bounds uniform over all frequencies and the inner interface estimates remain open.

## Closed tests on all three moving regions

[The joint result](../../PlasmaLean/Design/CircularWallStackFlux.lean) proves all three flux identities with independent closed tests on neighborhoods of the respective closures. The core contributes the negative of the inner face rate. The plasma annulus contributes the inner rate minus the outer rate. The fixed wall leaves just the positive outer rate for the vacuum. These rates use matching physical normal speeds.

[The endpoint theorem](../../PlasmaLean/Design/CircularWallFluxShellEndpoints.lean) verifies weak tangency and the remaining geometric hypotheses on the constructed equilibrium. The vacuum identity uses the projected response in L². No differentiability of the moving minimizer or boundary trace of this response is required. Uniform estimates for the test fields in thin regions remain open.

## Physical normal speeds and the energy coefficient

[The endpoint formula](../../PlasmaLean/Design/CircularWallRateShellEndpoints.lean) uses actual normal velocities. Differentiating in a local tube inverse removes angular drift, since the height vanishes identically at time zero. The two neighboring paths yield equal normal velocities on their common moving interface. The magnetic and compressive bulk contributions are separately nonnegative.

[The conditional estimate](../../PlasmaLean/Design/CircularWallPhysicalCoercivity.lean) yields strict energy growth for a fixed path if the two collar pairing bounds hold at the prescribed scales and at least one magnetic, compressive or interface cost is positive. Deriving these bounds for physical fields remains open. The expansion itself requires no such bounds.

## Matching interface images suffice for the energy expansion

[The endpoint result](../../PlasmaLean/Design/CircularWallCompatibleShellEndpoints.lean) now constructs both interface graphs. The neighboring paths need only carry the shared torus to the same set. The vacuum path still preserves the wall as a set and fixes the reference point on the axis. The total energy formula applies at zero exterior pressure.

[The graph proof](../../PlasmaLean/Design/CircularWallAutomaticGraph.lean) selects the closest intersection of a normal line with the moved face. Local uniqueness from the implicit function theorem makes this selector jointly C¹ near time zero. Compactness and periodicity give a common interval and exclude additional parts of the moved surface outside the graph. Openness of each core identifies its image without fixing an interior point for the two plasma paths. The sign of the resulting quadratic form remains open.

## The energy expansion for compatible graph motions

[The endpoint theorem](../../PlasmaLean/Design/CircularWallEnergyShellEndpoints.lean) now includes the total energy expansion when the exterior pressure vanishes. The two plasma pressures obey the existing small outer pressure restriction. The three deformations must carry each shared core to the same prescribed graph domain on its two sides.

[The interface calculation](../../PlasmaLean/Design/CircularWallGraphEnergy.lean) derives the bounds needed to pass to the limit from joint C¹ regularity and single-valuedness. Its coefficient adds the two signed surface terms to the quadratic bulk limit. Establishing graph representations for arbitrary compatible paths and bounding the signed terms for stability remain separate steps.

## Quadratic bulk limits in all three physical regions

[The frozen plasma steps](../../PlasmaLean/Design/CircularWallPlasmaStep.lean) and [their limits](../../PlasmaLean/Design/CircularWallPlasmaLimit.lean) use no assumed pointwise domination. [The assembled limit](../../PlasmaLean/Design/CircularWallBulkShell.lean) and [the endpoint theorem](../../PlasmaLean/Design/CircularWallBulkShellEndpoints.lean) allow independent smooth paths. The vacuum step uses zero exterior pressure. Compatibility of the moved interfaces, their swept energy and the surface coercivity estimates require additional arguments.

## Vacuum bulk limits for smooth wall-preserving paths

[The strong slope lemma](../../PlasmaLean/Design/CircularWallStrongSlope.lean) and [uniform distortion](../../PlasmaLean/Design/CircularWallUniformStretch.lean) prove the hypotheses of [the smooth path limit](../../PlasmaLean/Design/CircularWallSmoothLimit.lean). [The endpoint theorem](../../PlasmaLean/Design/CircularWallPathShellEndpoints.lean) supplies actual mapped weak minimizers and their zero-pressure bulk energy limit along jointly C² paths with jointly C² inverses, starting at identity and eventually fixing the base point and preserving the wall. The two plasma bulk terms and interface estimates are separate.

## Quadratic limit of the minimized vacuum energy

[The projection](../../PlasmaLean/Design/CircularWallShellProjection.lean) acts in the fixed reference region. [Transport bounds](../../PlasmaLean/Design/CircularWallCostBounds.lean) in both directions squeeze [the minimum bulk limit](../../PlasmaLean/Design/CircularWallMinimumBulkLimit.lean) to the squared norm of the projected first derivative. The theorem assumes C² diffeomorphisms, distortion tending to one and L² convergence of the reference difference quotient. No derivative of the minimizing field is assumed.

## Closed tests recover the two scalar cut fluxes

[Smooth angular approximants](../../PlasmaLean/Design/CircularWallSmoothAngle.lean) and [a periodic phase correction](../../PlasmaLean/Design/CircularWallDetect.lean) give [two physical closed tests](../../PlasmaLean/Design/CircularWallCutTests.lean). [The equivalence](../../PlasmaLean/Design/CircularWallCutEquivalence.lean) holds under the regular chart, seam, Piola and weak flux hypotheses. The volume integrals for the L² minimum recover the two prescribed cut values without assigning a classical surface trace.

## Two cut constraints imply all closed test moments

[The radial primitive](../../PlasmaLean/Design/CircularWallRadialExact.lean) uses local exactness on a convex slab. [The decomposition](../../PlasmaLean/Design/CircularWallSplitForm.lean) gives an angularly periodic test plus two constant coefficients. [The comparison theorem](../../PlasmaLean/Design/CircularWallCutMoments.lean) shows that continuous competitors with weak chart fluxes and the same two scalar cuts have the same closed-form moments and satisfy the exact energy comparison. This implication does not require traces of the minimum on cuts.

## The weak vacuum minimum in the mapped energy

[The weak region constructor](../../PlasmaLean/Design/CircularWallWeakRegion.lean) requires no continuity of the minimizing field. [The excess identity](../../PlasmaLean/Design/CircularWallLeastExcess.lean) compares the energy relative to any closed test with the transported competitor. [The endpoint theorem](../../PlasmaLean/Design/CircularWallMinimumShellEndpoints.lean) constructs mapped data and at zero exterior pressure identifies the difference in magnetic bulk with the squared L² distance on the displaced shell. This is a fixed-displacement statement.

## Weak vacuum minimization on displaced physical shells

[The Hilbert minimization](../../PlasmaLean/Design/CircularWallLeastShell.lean) fixes the pairings against all C¹ closed one-forms on neighbourhoods of the displaced region. [Weak vacuum equations](../../PlasmaLean/Design/CircularWallWeakShell.lean), [uniqueness and the physical pairing](../../PlasmaLean/Design/CircularWallLeastPair.lean) hold for [the constructed shells](../../PlasmaLean/Design/CircularWallHodgeShellEndpoints.lean). This formulation avoids taking traces of L² fields on cuts. Equivalence to a cut formulation, classical boundary regularity and differentiability in the displacement remain separate.

## Flux-preserving competitors on displaced shells

[The transported field](../../PlasmaLean/Design/CircularWallPushField.lean) is continuous on the image of the closed shell. [The weak law](../../PlasmaLean/Design/CircularWallFrozenDiv.lean) and [two cut identities](../../PlasmaLean/Design/CircularWallFrozenCuts.lean) give [an explicit competitor](../../PlasmaLean/Design/CircularWallTrialShellEndpoints.lean) for the permitted global C¹ displacements. A transported field can have nonzero curl. Energy minimization and regularity are separate issues.

## A mapped vacuum region for the energy comparison

[The region constructor](../../PlasmaLean/Design/CircularWallMakeRegion.lean) and [the shell theorem](../../PlasmaLean/Design/CircularWallMappedShell.lean) supply the vacuum region for [the same equilibrium](../../PlasmaLean/Design/CircularWallMappedShellEndpoints.lean). The homeomorphism fixes the chosen base point and preserves the wall, with small displacement and regular derivative on the closed shell. The displaced field must be continuous, satisfy the boundary-inclusive weak law and preserve the two cut values.

## Two scalar cut fluxes suffice for vacuum pairing

[The cut theorem](../../PlasmaLean/Design/CircularWallTwoCuts.lean) combines periodic primitives with a weighted variance argument to prove constancy up to the angular endpoints. [The vacuum pairing](../../PlasmaLean/Design/CircularWallTwoCutPair.lean) therefore needs just two scalar flux equalities. Preserving those two values remains a constraint on the displacement and field.

## Vacuum pairing under a physical displacement

[The displaced chart](../../PlasmaLean/Design/CircularWallMovedShell.lean) pulls weak solenoidality, including the boundary condition, back to the box and obtains the evaluation identity by composition. [The divergence lemma](../../PlasmaLean/Design/CircularWallMovedDiv.lean) supplies the physical weak law for smooth tangent fields on suitably identified embedded toroidal regions. [The endpoint theorem](../../PlasmaLean/Design/CircularWallMovedShellEndpoints.lean) still requires cut conservation for the pairing.

## Reference flux tests from tangency and zero divergence

[The seam construction](../../PlasmaLean/Design/CircularWallTestDescent.lean) and [extension lemma](../../PlasmaLean/Design/CircularWallTestExtension.lean) transfer periodic tests to the physical shell. [The divergence integral](../../PlasmaLean/Design/CircularWallShellDiv.lean) vanishes by tangency. [The endpoint theorem](../../PlasmaLean/Design/CircularWallReferenceShellEndpoints.lean) now supplies the reference weak flux tests. The deformed tests, cut and evaluation identities remain hypotheses.

## Small slopes and positive clearance of magnetic walls

The [normal graph theorem](../../PlasmaLean/Design/CircularWallNormalGraph.lean) now makes the derivative of the height smaller than the prescribed tolerance. [The physical chart](../../PlasmaLean/Design/CircularWallCoveredShellStack.lean) retains this bound. [Compactness](../../PlasmaLean/Design/CircularWallClearance.lean) supplies positive clearance for each selected wall. The clearance can depend on the wall and the proof gives no uniform ratio of maximum to minimum thickness.

## Exact coverage of the physical vacuum region

[The coverage theorem](../../PlasmaLean/Design/CircularWallCoverWall.lean) uses radial membership and the ambient homeomorphism to identify the chart image exactly with the physical closed shell. [The endpoint construction](../../PlasmaLean/Design/CircularWallCoveredShellEndpoints.lean) supplies this chart together with a positive Jacobian, injectivity on the open cell and the [physical pairing implication](../../PlasmaLean/Design/CircularWallPhysicalPair.lean). The weak flux tests and the two cut constraints are still hypotheses.

## Positive normal graphs for the enclosing magnetic wall

[The graph theorem](../../PlasmaLean/Design/CircularWallNormalGraph.lean) turns spatial C¹ closeness and disjointness from the closed core into a periodic normal graph of arbitrarily small positive height. [The endpoint construction](../../PlasmaLean/Design/CircularWallGraphShellEndpoints.lean) applies it to the magnetic wall of the same equilibrium. This gives the height hypothesis for the vacuum chart. Identifying the chart image with the physical shell and establishing the remaining energy hypotheses are separate steps.

## Magnetic walls enclosing controlled vacuum shells

[The endpoint construction](../../PlasmaLean/Design/CircularWallShellEndpoints.lean) encloses the plasma core by a magnetic torus of the same exterior field. [The shell estimate](../../PlasmaLean/Design/CircularWallThinShell.lean) keeps the whole closed intervening region inside a prescribed open neighbourhood and gives spatial C¹ control after angular reflection. The normal graph description used for stability remains separate.

## Physical magnetic barriers outside the second pressure interface

[The endpoint theorem](../../PlasmaLean/Design/CircularWallBarrierEndpoints.lean) now attaches analytic magnetic barriers to the same exterior field as the weak equilibrium. They occur in every open neighbourhood of the outer interface inside the vacuum collar. A lifted physical return preserves the cylindrical flux density times the section Jacobian. We choose a transverse side at the highest point of the section and [suspend a nearby invariant curve](../../PlasmaLean/Design/CircularWallClockExterior.lean). Flow uniqueness separates the surfaces. A vertical ray and connectedness exclude the entire closed plasma core. [The new path component](../../PlasmaLean/Design/CircularWallBarrierStack.lean) containing the reference point contains that closed core. Boundedness of this component and control of the full intervening shell still need proof. This branch retains the small second pressure drop and nonzero residual current restrictions.

## Exterior accumulation for a variable flux density

[The weighted theorem](../../PlasmaLean/Design/CircularWallWeightedAccumulation.lean) allows a positive periodic analytic density in place of constant area. The proof integrates the density vertically from the central circle. [Analyticity of this primitive](../../PlasmaLean/Design/CircularWallAnalyticPrimitive.lean) near the circle gives a uniform chart by periodicity. [The conjugated return](../../PlasmaLean/Design/CircularWallNormalize.lean) has determinant one. Pulling back the invariant curves preserves positive height and the angular coordinate. A compactness estimate controls the derivatives uniformly. This removes the density normalization assumption from the return theorem. The physical section and suspension remain open.

## A real analytic invariant curve theorem without twist

[The real analytic theorem](../../PlasmaLean/Design/CircularWallAnalyticAccumulation.lean) assumes a degree-one annular lift, analytic with determinant one on a central band and acting on its central circle by a rotation retained at exponent three. For every positive tolerance there is an irrational rotation within that tolerance and an analytic conjugate curve with a strictly positive minimum height. Its parametrization and derivative are uniformly close to those of the central circle. The frequency may equal the original rotation. [Local injectivity](../../PlasmaLean/Design/CircularWallLocalInjective.lean) follows on a smaller band by compactness and periodicity. [Complexification](../../PlasmaLean/Design/CircularWallCanonicalExtension.lean) carries the determinant law to a uniform tube. The physical application requires normalizing the magnetic flux density, identifying the return and suspending the curves.

## Exterior accumulation on a common analytic strip

[The accumulation theorem](../../PlasmaLean/Design/CircularWallAccumulation.lean) gives an invariant analytic curve above the central circle for every positive tolerance. The frequency, parametrization and first derivative approach the central data on a strip whose width is independent of the tolerance. The minimum height is strictly positive for each curve. [Uniform trial estimates](../../PlasmaLean/Design/CircularWallTubeBand.lean) follow from a single canonical complex tube. [The intersection argument](../../PlasmaLean/Design/CircularWallActionBand.lean) uses preserved action on a real band. All smallness choices are internal. The hypotheses still require an analytic area preserving return in canonical coordinates with the stated complex extension and real band conditions. The physical application remains open.

## Exterior invariant curves from canonical return bounds

[The invariant curve theorem](../../PlasmaLean/Design/CircularWallInvariant.lean) now constructs the translated family and removes both translations. It assumes [uniform bounds on a canonical return](../../PlasmaLean/Design/CircularWallBand.lean), explicit smallness inequalities and intersection of each translated curve with its image. [Restarting the iteration](../../PlasmaLean/Design/CircularWallCompare.lean) at an existing solution displaced by the change of launch height gives a nearby solution. Local uniqueness identifies it with the chosen solution and yields [joint continuity of the translation vector](../../PlasmaLean/Design/CircularWallWindowContinuous.lean). The selected exact analytic curve has strictly positive minimum height. Applying this theorem to the final physical return and suspending the curve to a magnetic wall remain open.

## Local uniqueness of the translated curve

[Local uniqueness](../../PlasmaLean/Design/CircularWallUnique.lean) holds for sufficiently close analytic solutions with the same launch point and Diophantine frequency in the canonical return chart. First [the homogeneous linear problem](../../PlasmaLean/Design/CircularWallKernel.lean) has only the zero solution by averaging, irrational rotation density and analytic continuation. Thus the correction bounds hold for every pinned solution. In the exact frame of one curve the other gives [a difference equation](../../PlasmaLean/Design/CircularWallDifference.lean) forced by the Taylor remainder. [The resulting distance estimate](../../PlasmaLean/Design/CircularWallDistance.lean) is quadratic in the initial separation. Iterating on shrinking strips proves equality on a positive strip and equality of both translations. Parameter dependence and verification of the physical hypotheses remain open.

## Convergence of the translated return iteration

[The translated solver](../../PlasmaLean/Design/CircularWallSolve.lean) produces an exact analytic curve for a fixed rotation and launch point under uniform canonical return estimates and explicit initial smallness. [One correction](../../PlasmaLean/Design/CircularWallCanonicalStep.lean) costs at most a constant times the error divided by the strip loss to power 21. The next error is quadratic with loss to power 42. Halving the strip loss and reducing the target error by a factor of two to power 44 per step leaves room to control one derivative. [The limit proof](../../PlasmaLean/Design/CircularWallTrialLimit.lean) preserves the pin and both periodicity and reality conditions. The return still includes two constant translations. To use exterior selection we need parameter dependence, intersection and estimates for the actual physical return.

## One translated correction with a fixed launch point

[The translated step](../../PlasmaLean/Design/CircularWallTranslatedStep.lean) controls the new defect by the frame column errors times the correction size plus the Taylor remainder. In canonical area coordinates the two shifted slopes have means one and zero. A vertical translation first removes the normal mean. The horizontal translation changes both equations. Its normal response solves a rotation equation with value zero at the origin. Bounding this response on a fixed narrower strip makes the tangential denominator at least one half, independently of the strip loss used for the current step. [The two pinned equations](../../PlasmaLean/Design/CircularWallTranslatedPair.lean) thus admit analytic corrections even for zero shear. The estimates assume the stated strip, slope, divisor and frame bounds. Iteration, parameter dependence and the physical exterior wall remain open.

## Exterior graph selection without a twist assumption

[The endpoint theorem](../../PlasmaLean/Design/CircularWallOrientedEndpoints.lean) now retains the exponent-three Diophantine bound for the final winding. Inspired by [Fayad and Krikorian](https://numdam.org/articles/10.24033/asens.2093/), [the selection argument](../../PlasmaLean/Design/CircularWallTranslations.lean) assumes a family of translated curves and an intersection for each with its image. If the tangential error at the upper height vanishes at the central frequency, use that curve. Otherwise a nearby retained frequency makes the error at zero height have the opposite sign. Continuity in height gives a positive root. Intersection then cancels vertical translation. A meeting with the central circle would propagate along a dense orbit, contradicting the positive pinned height. The translated family and its suspension for the actual exterior return remain open.

## Simultaneous deformations of the two graph cores

[The extension](../../PlasmaLean/Design/CircularWallExtendGraph.lean) moves each point along its normal ray. The displacement decreases linearly to zero at the ends of a smaller interval. Strict monotonicity on each ray and uniqueness across the angular seams give a homeomorphism. Its maximum displacement is controlled by height alone.

[Simultaneous extension](../../PlasmaLean/Design/CircularWallNestedGraphs.lean) uses disjoint neighbourhoods of the two surfaces avoiding the reference point and the wall. Consequently the path components bounded by the two graphs are nested automatically.

[Graph comparison](../../PlasmaLean/Design/CircularWallGraphComparison.lean) gives the three sweep identities and the finite energy formula without assuming ambient topological maps. The material maps in each region still require differentiability and the stated reference data. The topological extension is used only to determine the new regions. The magnetic wall and physical stability hypotheses remain open.

## Pressure changes from the moved domains

[The changed core](../../PlasmaLean/Design/CircularWallChanged.lean) gains the positive layer and loses the negative layer up to sets of zero volume. The deformation is a uniformly small ambient homeomorphism carrying the original boundary onto a small continuously differentiable normal graph. It need not preserve the normal rays. Outside a fixed strip a short segment to the preimage misses the torus. Within the strip, follow the normal ray to an endpoint without crossing the moved boundary.

[The volume calculation](../../PlasmaLean/Design/CircularWallRegionMap.lean) converts reference pressure changes into physical integrals. For the shell the common interior cancels before integrating, avoiding any need to extend the shell field through the entire core.

[The three-region comparison](../../PlasmaLean/Design/CircularWallDomainComparison.lean) proves all three signed sweep identities for nested mapped regions inside a fixed wall. It uses the two boundary graphs, the computed volume factors, and the reference map and field hypotheses. Selecting the magnetic wall and proving the physical flux and variation estimates remain open.

## Outward normal coordinates on the nested equilibrium

[The choice of side](../../PlasmaLean/Design/CircularWallSideChoice.lean) uses the bounded nonempty core, its definition as a path component and the two connected collar sides. The inverse function theorem gives a neighbourhood of the entire surface. Both sides cannot be outside the closed core or both inside the core. Reversing the normal if necessary therefore provides the correct sign on a uniform interval.

[The oriented construction](../../PlasmaLean/Design/CircularWallOrientedEndpoints.lean) chooses the first orientation before the shell and carries the second through the matched vacuum pairing for the same equilibrium. The positive ray points outwards, so the stored normal used for the normal component of the surface acceleration points inwards.

A magnetic wall at a suitable height is still required. The result also leaves the physical weak tests, changes of domains and uniform energy estimates to be proved.

## Matched straight angles and variable wall heights

[The matched face](../../PlasmaLean/Design/CircularWallMatched.lean) has both the straight exterior field direction and a winding trace for the same field and jump. The inverse label preserves both periods of the potential.

[The graph chart](../../PlasmaLean/Design/CircularWallGraphChart.lean) stretches each radial interval to its own positive height. Injectivity, the positive Jacobian and the comparison homotopies hold for every sufficiently small continuously differentiable periodic height. [The vacuum theorem](../../PlasmaLean/Design/CircularWallGraphPair.lean) constructs the two continuous flux pullbacks by inversion of the chart differentials. The physical pairing follows if these fluxes annihilate periodic gradients and have the same cuts, with the fixed field evaluated at the moved points.

The arbitrary height need not describe a magnetic wall. Its existence and orientation, the test identities for the chosen fields and the physical domain comparison are further requirements.

## Normal collars and signed volume integrals

[Normal coordinates](../../PlasmaLean/Design/CircularWallTubeInjective.lean) are injective away from the angular seams for a common positive thickness on each fixed face. A continuous unit normal is automatically analytic here. [The volume factor](../../PlasmaLean/Design/CircularWallTubeFactor.lean) divided by surface density equals one at height zero and stays between one half and two on a thinner collar.

[The pressure sweep](../../PlasmaLean/Design/CircularWallSweepRadius.lean) equals the integral over the positive layer minus the integral over the negative layer in physical space. This applies to every sufficiently small continuous height using the computed volume factor, with pressure continuous in a neighbourhood. [Nearby charts](../../PlasmaLean/Design/CircularWallTubeChart.lean) satisfy the straight homotopy requirement in the same surface coordinates.

One still needs to match the surface parametrizations, fix the outward orientation and prove that the signed layers represent changes of the three regions under the admissible deformations. Flux estimates and regularity of these motions also remain open.

## Vacuum pairing from two conserved cut fluxes

[Vacuum transport](../../PlasmaLean/Design/CircularWallVacuumCuts.lean) compares two product charts by contracting each to the same equilibrium surface inside the vacuum extension. Curl symmetry converts the derivative to a periodic gradient. For continuous fluxes annihilating such gradients, the surface potential leaves only its two periods. Fubini identifies their coefficients with integrated cut fluxes.

[Reference coordinates](../../PlasmaLean/Design/CircularWallVacuumPair.lean) recover the magnetic cross pairing for the exterior branch of the curved stack under the stated flux pullback equations and injectivity of the reference chart on the open cell. The parameter seams and their images have zero volume. This step includes the Jacobian and uses the same exterior field as the equilibrium.

The admissible charts, their flux regularity, signed sweep identities and uniform component estimates must still be realized. The argument currently uses continuous fluxes in the charts and makes no assertion about arbitrary square-integrable vacuum variations.

## Conserved magnetic pairings in both plasma regions

[The plasma pairing theorem](../../PlasmaLean/Design/CircularWallFrozen.lean) applies to the scaled fields in the curved stack with its inner frame. The core and shell each admit a displacement radius. For any locally continuously differentiable displacement smaller than this radius, the frozen field law implies the pairing used in the energy subtraction. The radius keeps the straight interpolation inside the vacuum extension.

[Weak tangency](../../PlasmaLean/Design/CircularWallTangent.lean) follows by localizing a scalar test times the reference field and using the divergence theorem for fields tangent to a torus. In the shell one subtracts the two core integrals. [Transport](../../PlasmaLean/Design/CircularWallTransport.lean) uses curl symmetry to express the interpolation derivative as an exact differential and integrates it by Fubini.

The outer vacuum requires a different argument because the transported field may vary with fixed cuts. The signed volume changes, component controls and physical realization of the paths are also still open in Lean.

## Finite energy comparison for three regions

[Regional subtraction](../../PlasmaLean/Design/CircularWallRegion.lean) starts with the original change in magnetic and adiabatic energy in reference coordinates, scaled by twice the permeability. It uses the fixed pairing with the equilibrium field to complete the square. Adding the linear volume term to compression leaves a change in integrated total pressure.

[The three-region comparison](../../PlasmaLean/Design/CircularWallComparison.lean) combines the core, shell and vacuum contributions. Given their signed swept volumes weighted by total pressure, the excess is exactly the normalized bulk change plus the two moving surface terms. The factors of field amplitude and angular area are included.

[Pathwise energy growth](../../PlasmaLean/Design/CircularWallPathEnergy.lean) now applies to this original normalized energy change assuming the three sweep identities, conservation of the pairings, the bulk limit, domination of the surface quotients and the component estimates. The geometric derivation of these hypotheses from physical deformations and the cut flux constraints remains open in Lean. The result gives no uniform neighbourhood over all paths.

## Second variation along a fixed motion

[Pressure balance](../../PlasmaLean/Design/CircularWallBalanced.lean) now links the two faces to the unscaled vacuum fields in the constructed equilibrium. Along the negative of the chosen normal, the derivative of the exterior minus interior total pressure gives the signed curvature difference. A moving normal segment has the corresponding quadratic pressure work, even when its endpoint changes sign.

[The integrated surface limit](../../PlasmaLean/Design/CircularWallMotion.lean) and [the bulk calculation](../../PlasmaLean/Design/CircularWallBulkLimit.lean) use dominated convergence under stated integrability hypotheses. The magnetic and adiabatic terms require only first derivatives of the field difference and volume change.

[The two-interface result](../../PlasmaLean/Design/CircularWallMotionEnergy.lean) starts with the bulk limit and adds both moving surface integrals. Under the component pairing hypotheses it controls the weighted half derivatives and gives a positive quadratic lower bound along each fixed motion with positive bulk coefficient. The interval can depend on the motion. Still needed are the physical reduction to this subtracted expression, the geometric identification and bounds of the pairings, and the corresponding regularity and domination results. This does not establish general nonlinear stability.

## Signed curvature on both moving interfaces

[Both equilibrium faces](../../PlasmaLean/Design/CircularWallCurvedEndpoints.lean) now have a positive area density, a choice of periodic unit normal and the two tangential velocities on the same surface. The normal may be chosen with either sign. In the convention of the paper, use the negative of the outward normal in the normal component of the second derivative.

[The energy estimate](../../PlasmaLean/Design/CircularWallCurvedEnergy.lean) uses the difference of these two normal components integrated against squared displacement and surface area. The flux tests use displacement times area density. The first thickness threshold only needs the first curvature bound. After the outer face is fixed its own curvature cost is absorbed by taking the wall sufficiently close. This removes a uniform outer curvature hypothesis from the conditional estimate.

The component pairing identities and their costs are still hypotheses. Identification with the physical second variation, including normalization and orientation, and the geometric estimates for the volume collars remain open in Lean.

## Energy control from volume and boundary pairings

[The pairing criterion](../../PlasmaLean/Design/CircularWallPairingEnergy.lean) takes continuous volume and boundary coefficients in a collar chart. It bounds the integrated pairings against derivatives of a test function and the value term used for a cutoff. The far face takes only values and tangential derivatives. The toroidal pairing against one bounds the missing mean. These calculations give the directional and mean inequalities with a common factor of 32.

Deriving these identities and coefficient costs from the physical domains, bounding the signed curvature term and proving the second variation formula remain open.

## The energy criterion for continuous densities

[The density theorem](../../PlasmaLean/Design/CircularWallDensityEnergy.lean) replaces the abstract assumptions on the Fourier coefficients and dual norm by proofs for continuous complex densities. Parseval in each variable, with dominated summation across the other integral, yields the exact squared norm on the angular cell. Cauchy–Schwarz supplies the dual estimate. Only the restriction of the linear functional to continuous tests is used for flux.

The remaining inputs are integral flux estimates in collar coordinates, the separate mean estimates and the lower bound for the physical second variation.

## Eliminating the finite directional test hypotheses

[The thin collar criterion](../../PlasmaLean/Design/CircularWallThinEnergy.lean) derives all finite directional tests by extending each Fourier character constantly in the normal coordinate. The first thickness threshold is chosen before the second sheet. The threshold for the wall may then depend on the chosen sheet and spacing.

The inward flux estimate may use a separate fixed collar. Only the outward estimate is used for the small low modes. The mean pairing, the density hypotheses, the bulk flux bounds and the lower bound on the second variation remain inputs.

## The exterior clock in the energy criterion

[The clock-weighted energy theorem](../../PlasmaLean/Design/CircularWallClockEnergy.lean) uses the Fourier coefficients of the surface density multiplied by the exterior speed. The positive lower bound on speed controls division by it in the dual estimate. For the derivative tests, multiply the two inverse frame coefficients by the speed before extending the test functions. This keeps the original field directions in the flux hypotheses.

Both straight faces of the equilibrium provide the required coordinates. The result is conditional on the collar and finite tests, the density assumptions and the second variation bound.

## Straight directions for both pressure sheets

[The straight-face result](../../PlasmaLean/Design/CircularWallStraightEndpoints.lean) reparametrizes each sheet by its exterior winding coordinate. The image is unchanged. The inverse label preserves embeddedness, the tangent frame and analyticity. In these coordinates the exterior field is the image of the constant winding direction multiplied by a positive analytic speed.

The two test faces come from the same equilibrium, with the inner coordinate system fixed first. Multiplying the surface density by the speed converts the finite directional tests into the tests of the exterior field. The corresponding high-frequency estimates and physical stability hypotheses remain to be established.

## A collar test criterion for the two-sheet energy

[The criterion](../../PlasmaLean/Design/CircularWallCriterion.lean) controls the energy and both half-order norms assuming directional flux bounds on analytic collar tests, a squared-integrable density with Parseval control, finitely many tests in an irrational direction, the two mean bounds and the lower bound on the second variation. The proof estimates the two terms produced by the inverse frame using the weighted extensions. The derivative of the coefficients contributes a bounded term of order zero.

This removes the separate Fourier derivative estimates from the hypotheses. Relating the irrational directions to the actual angular coordinates, deriving the bulk inequalities and verifying the second variation are further steps.

## Weighted tests for the inverse frame

[The weighted extension theorem](../../PlasmaLean/Design/CircularWallFrameExtension.lean) applies to the analytic frames of the two pressure sheets. For either coefficient expressing a fixed coordinate direction in the frame, multiply a trigonometric polynomial by that coefficient. Its analytic periodic extension has squared first-order bulk norm at most a fixed multiple of the original polynomial’s squared half-order norm. The opposite-face estimate has the additional inverse-height factor.

The product estimate uses a uniform bound on the coefficient and its first derivatives. The geometry of the actual plasma regions still enters through the transfer of these flat tests to volume flux estimates.

## Analytic Fourier extension into a flat collar

[The cylinder extension](../../PlasmaLean/Design/CircularWallCylinder.lean) realizes a finite Fourier polynomial as the boundary value of an analytic function. Parseval on each angular face and explicit differentiation bound the integrated squared first-order norm by the squared half-order norm of the polynomial. The squared first-order norm on the opposite face is bounded by the same quantity divided by the height.

These are actual integrals with normalized angular measure on a flat cylinder. The opposite-face estimate gives a way to handle a moving second boundary after the first spacing is fixed. Coordinate changes, the geometric flux inequalities and the physical second variation remain to be verified.

## A conditional energy estimate for two moving sheets

[The Fourier criterion](../../PlasmaLean/Design/CircularWallEnergy.lean) derives an energy lower bound and controls the two squared half-derivative norms from two weighted derivative tests, finitely many estimates along irrational windings, a separate mean test on each surface and a lower bound on the second variation. Weighted duality bounds the high frequencies. The finite tests for the inner sheet are chosen first. The estimate tolerates a finite coupling cost multiplying the outer displacement, since the outer tests can then be made more stringent.

These are sufficient conditions on Fourier data. The geometric test estimates for the actual plasma, the energy variation formula and stability under perturbations still require proof.

## Analytic frames for the stability argument

[The frame theorem](../../PlasmaLean/Design/CircularWallEndpoints.lean) supplies analytic components in the two angle coordinates for the actual traces on both sheets, retaining the exterior equilibrium witness. The frame determinant never vanishes. On a compact angle cell, the sum of the absolute values of a covector on the two directions controls its norm.

The inverse coefficients are analytic and inherit the periods. The product rule now expresses a weak derivative test in any fixed direction as two tests along the fields and a term without derivatives of the test function. Estimating these tests by the magnetic energy, controlling low frequencies and establishing the full stability statement remain to be done.

## A pressure interval at prescribed endpoints

[The endpoint theorem](../../PlasmaLean/Design/CircularJumpEndpoints.lean) allows any central pressure P above an exterior pressure H. On the same two distinct sheets, every intermediate pressure Q in a nonempty interval immediately above H gives a weak equilibrium with independent traces. The field scale varies with Q and stays above a prescribed threshold. In particular one may take H = 0.

The proof starts with a first drop P − H and a variable auxiliary exterior pressure below H. Rescaling all fields together and adjusting the constant pressure offset gives the desired endpoints. The two sheet currents are nonzero with opposite signs. The outer magnitude and the magnitude of the residual are each strictly smaller than the inner magnitude, which is below the given tolerance. Exact cancellation and unrestricted intermediate pressures remain open in Lean.

## Independent traces across both pressure drops

[The theorem](../../PlasmaLean/Design/CircularJumpAngleConstruction.lean) gives independent traces on both interfaces of the same distributional equilibrium for every sufficiently small positive second pressure drop. Each distance from the opposite field line is bounded below uniformly in position. The bounds may depend on the chosen equilibrium.

In the coordinates straightening the exterior winding, alignment is equivalent to one scalar directional derivative equalling the intermediate winding. This derivative depends jointly continuously on pressure and the angles, by uniform convergence of the label derivatives in the Newton iteration. Compactness and periodicity propagate avoidance of that value from zero pressure jump to a short interval. The two sheet currents have opposite signs with a nonzero residual. Neither exact cancellation nor a stability theorem follows from this result.

## Opposing currents on separated pressure sheets

[The construction](../../PlasmaLean/Design/CircularJumpOpposedConstruction.lean) prescribes the first pressure drop and an upper bound on the first current. On a fixed displaced interface the second sheet current can be chosen with opposite sign and strictly smaller magnitude for every sufficiently small additional pressure drop. The exterior period remains nonzero.

At equal pressure, the difference of potential gradients satisfies a homogeneous linear equation along the seed trajectories. Contact propagates along one whole trajectory and forces equality of windings. Different windings therefore give uniformly independent traces. Evaluating the difference of potentials at critical points in the two coordinate systems orders the periods strictly. Analytic dependence preserves this sign for small pressure drops. The outer angle estimate for positive drops remains to be proved.

## Forced alignment at both zero-current interfaces

[The alignment theorem](../../PlasmaLean/Design/CircularBadAlignment.lean) uses the very same exterior field that gives distributional equilibrium. At a point on each sheet the inward trace is a scalar multiple of the outward trace with absolute multiplier strictly below one. The points are on distinct surfaces.

The vanishing meridional periods allow a linear combination of the two potentials to be periodic in both angles. At an extremum its differential vanishes. Tangency makes the corresponding combination of the fields zero, and the strict pressure drop gives the norm inequality. This rules out everywhere independent traces on either zero-current sheet. It leaves open a shell carrying a nonzero intermediate period and opposite sheet currents.

## Prescribed central and exterior pressures with zero sheet currents

[The new theorem](../../PlasmaLean/Design/CircularBadEndpoints.lean) fixes any central and exterior pressures P > H, permeability and amplitude threshold. It supplies separated shells with irrational field lines at the interfaces. After choosing the surfaces, the intermediate pressure Q can be selected strictly between the endpoints and arbitrarily close to H. All meridional circulations vanish. The exterior field is defined on a vacuum collar. Both magnetic divergence and force balance hold distributionally.

[The normalization](../../PlasmaLean/Design/CircularBadNormalize.lean) selects a positive second drop s from the density-one set, with first normalized drop t. The new amplitude satisfies L² = μ(P−H)/(t+s). As s tends to zero the amplitude approaches its original value and Q approaches H. [Rescaling](../../PlasmaLean/Design/CircularBadRescale.lean) preserves both jump equations with this single amplitude. The intermediate pressure is selected, and the theorem leaves opposite nonzero currents, angular separation, coils and stability open.

## Exact separated equilibria with zero meridional periods

[The theorem](../../PlasmaLean/Design/CircularBadConstruction.lean) starts from any first pressure drop and arbitrarily large amplitude threshold. It gives exterior magnetic tori of the zero-period continuation accumulating at the original torus. For each such shell a density-one set of positive normalized second drops gives [exact distributional equilibria](../../PlasmaLean/Design/CircularBadStacks.lean) with zero meridional circulation in all three regions. Both sheets have zero net current individually.

[The arithmetic argument](../../PlasmaLean/Design/CircularBadSides.lean) perturbs coprime one-sided rational approximants by the signed quantity √2/(8q²). [The quadratic norm](../../PlasmaLean/Design/CircularBadQuadratic.lean) gives a point-dependent exponent-one bound. Simultaneously [the exponent-three constant](../../PlasmaLean/Design/CircularBadNear.lean) stays uniform for the return-map theorem. This enables [zero-period selection](../../PlasmaLean/Design/CircularBadWindow.lean) on the displaced surface itself. Independent prescription of both drops, opposite nonzero currents, the required angular separation, coils and stability remain open in Lean.

## Exact weak equilibrium for a small additional pressure drop

[The construction](../../PlasmaLean/Design/CircularJumpConstruction.lean) now gives [two families](../../PlasmaLean/Design/CircularJumpTraces.lean) of separated, distributionally balanced pressure interfaces. Start with either vacuum continuation as the intermediate field. Choose one of the exterior tori and a tolerance on the exterior period coefficient. There is then a positive interval of additional pressure drops on which both jumps are exact. The new exterior field is vacuum in a collar, tangent and straightened with the same irrational winding as the intermediate field on that torus. Its period coefficient lies within the chosen tolerance of the intermediate value. Starting with the zero-period continuation makes the final circulation arbitrarily small.

[Arithmetic accumulation](../../PlasmaLean/Design/CircularJumpSides.lean) uses rational spacing and a dyadic sum to retain exponent three on both sides. [The analytic iteration](../../PlasmaLean/Design/CircularJumpOrbitControl.lean) controls changes from an arbitrary initial meridional period. [The exact stack](../../PlasmaLean/Design/CircularJumpStack.lean) obeys distributional magnetic and force balance. This additional drop is selected after separation. The construction does not impose an independently prescribed second drop or exact cancellation of the final current.

## Pairwise Lipschitz control of invariant curves on a common complex strip

[The combined theorem](../../PlasmaLean/Design/CircularSixDependenceConstruction.lean) now supplies a Lipschitz family of section curves for each fixed pressure continuation. On a common complex strip the difference of any two normalized lifts is bounded by a constant times the difference of their retained angular shifts.

[Restarting the iteration](../../PlasmaLean/Design/CircularSixRestart.lean) at a solved curve makes the initial residual proportional to the change in target rotation. [Uniqueness](../../PlasmaLean/Design/CircularSixUnique.lean) follows by matching angular coordinates at two consecutive iterates, using twist to identify the point and then using density of the irrational orbit. The equality up to phase continues holomorphically. [Fixing the phase](../../PlasmaLean/Design/CircularSixPin.lean) at angular coordinate zero gives [the pairwise estimate](../../PlasmaLean/Design/CircularSixLipschitz.lean). The constants can depend on the chosen field and arithmetic cutoff. The analogous pressure iteration and uniform estimates as the pressure scale changes are still needed for the separated exact jump.

## Exact magnetic balance across two distinct interfaces

[The combined theorem](../../PlasmaLean/Design/CircularShellBalanceConstruction.lean) constructs three vacuum regions with distinct interfaces. The first pressure jump is exact. The physical intermediate field is unchanged across the shell. On each selected outer surface the new exterior field is exactly tangent, with zero meridional circulation. The two current increments therefore cancel. The assembled magnetic field has zero distributional divergence. Its outer squared-norm jump misses the required value by less than any prescribed positive tolerance, uniformly on the selected surface.

[Period transport](../../PlasmaLean/Design/CircularShellFlux.lean) uses a change of parametrization and a homotopy within the original exterior collar. [Orthogonal projection](../../PlasmaLean/Design/CircularShellProject.lean) preserves the pulled-back one-form and subtracts precisely the squared normal component from the squared norm. [Vacuum continuation](../../PlasmaLean/Design/CircularShellCorrected.lean) realizes this projected trace in a new collar. [The balance theorem](../../PlasmaLean/Design/CircularShellTwoFaces.lean) gives weak force equilibrium if the outer jump is exact. Neither the shell thickness nor the exterior collar width has a uniform positive lower bound in this construction. Exact matching, exterior straightening, finite coils and stability remain open in Lean.

## Arbitrarily small errors at a distinct second interface

[The new theorem](../../PlasmaLean/Design/CircularShellTrialConstruction.lean) keeps the scale and both vacuum continuations fixed. For any positive tolerance there are exterior magnetic tori of the intermediate field arbitrarily close in frequency to the central torus. On each selected surface the physical exterior field is within that tolerance of a tangent vector at every point. Its squared norm differs from the prescribed second pressure level by less than the same tolerance uniformly. The first interface stays exact. The shell may shrink to zero thickness.

[The potential](../../PlasmaLean/Design/CircularShellMarked.lean) of each swept field is real analytic on the angular cover. Its two increments are constant. For poloidal and toroidal coefficients b and c and straight winding ω, [the action](../../PlasmaLean/Design/CircularShellAction.lean) satisfies bω+c > 0. The zero poloidal period branch recovers the original immersed seed hypotheses. [The error estimate](../../PlasmaLean/Design/CircularShellDefect.lean) uses compactness of the central torus and its tangent data. An exact second jump at positive separation and the subsequent coil and stability conclusions remain open in Lean.

## Closed shell containment for both realized fields

[The construction](../../PlasmaLean/Design/CircularShellConstruction.lean) now supplies exterior tori with nested cores and [the geometric conditions for the three-region balance theorem](../../PlasmaLean/Design/CircularShellThreshold.lean). The closure of the original core lies inside the displaced core. The closure of the displaced core minus the original open core lies entirely in the collar where the selected field is vacuum.

[The swept parametrizations](../../PlasmaLean/Design/CircularShellClose.lean) approach the central parametrization in position and first derivative for each fixed field. [The central image](../../PlasmaLean/Design/CircularShellOriginal.lean) agrees with the original surface. A compactness argument converts small changes in parameter coordinates to small Lipschitz displacements in physical space.

[An ambient homeomorphism](../../PlasmaLean/Design/CircularShellAmbient.lean) realizes that displacement while fixing the axis base point and every point outside the collar. [Transport of the path components](../../PlasmaLean/Design/CircularShellHomeo.lean) gives the required containment. The second jump with a new exterior field on the moved surface remains open.

## Exterior analytic tori for the two realized pressure fields

[The combined theorem](../../PlasmaLean/Design/CircularSweepConstructionOuter.lean) applies the exterior construction to [the same two fields](../../PlasmaLean/Design/CircularSweepRealized.lean) realizing the pressure traces. For each field there are arbitrarily close distinct retained shifts whose embedded analytic field tori avoid the entire closure of the central core.

[The sign test](../../PlasmaLean/Design/CircularSweepExterior.lean) starts at a highest point of the original section. A local inverse gives a point of the launch band strictly above that height. The upward ray misses the torus and cannot lie in the bounded core. Path connectedness propagates this conclusion along the selected side of the band and [around each displaced torus](../../PlasmaLean/Design/CircularSweepOutside.lean).

[Physical circulation](../../PlasmaLean/Design/CircularSweepFamily.lean) equals $L(2\pi\beta)$ on the intermediate family and zero on the total-jump family. These are separate families. The new pressure jump must still be solved on the displaced intermediate surface.

## Poloidal circulation on the displaced surfaces

[The two-branch construction](../../PlasmaLean/Design/CircularSweepConserved.lean) preserves poloidal circulation between the original and displaced tori for each fixed vacuum field. [The equality](../../PlasmaLean/Design/CircularSweepCirculation.lean) holds at any pair of toroidal angles.

[The central lift](../../PlasmaLean/Design/CircularSweepBase.lean) recovers the marked launch loop with its original phase. [A smooth deformation](../../PlasmaLean/Design/CircularSweepDeform.lean) interpolates lifted angles and signed distances in the vertical direction from the section graph. The entire deformation stays in the launch band. [The vacuum homotopy argument](../../PlasmaLean/Design/CircularSweepLoop.lean) then preserves circulation. Both launch loops use the negative poloidal parameter, fixing the orientation in the comparison.

The result controls one period for a single field at a time. Exterior orientation and the pressure jump on the displaced torus remain open.

## Embedded analytic field tori disjoint from the original surface

[The combined construction](../../PlasmaLean/Design/CircularSweepConstruction.lean) supplies embedded analytic field tori in the vacuum collar for each fixed admissible field on either branch. Every sufficiently close distinct retained shift gives an irrational field torus. Its straight-line winding is the section marking integer minus the shift divided by two pi.

[Analyticity across the seam](../../PlasmaLean/Design/CircularSweepLaunch.lean) follows from uniqueness of the magnetic trajectories and joint analyticity in the launch point and time. [The embedded torus theorem](../../PlasmaLean/Design/CircularSweepTorus.lean) proves injectivity modulo periods and verifies field tangency for every positive rescaling.

[Separation](../../PlasmaLean/Design/CircularSweepFlanks.lean) uses disjointness on the physical launch section, positive cylindrical radius and uniqueness at each azimuth. [The original torus](../../PlasmaLean/Design/CircularSweepCover.lean) is covered by the trajectories from its central section. This compares trajectories of one fixed field. Identifying the exterior side, controlling the periods and solving the new pressure jump on the moved surface remain open.

## Ordered invariant curves on both sides of the section graph

[The two pressure branches](../../PlasmaLean/Design/CircularSixOrdered.lean) now have [strictly ordered nearby lifts](../../PlasmaLean/Design/CircularSixFlanks.lean) for central rotations satisfying the exponent-three condition. [Retained shifts](../../PlasmaLean/Design/CircularSixSides.lean) of exponent six approach the central shift from both directions. Each curve is analytic with angular derivative at least one eighth.

[Distinct shifts cannot share a point](../../PlasmaLean/Design/CircularSixDisjoint.lean) because the angular discrepancy on a shared orbit would grow linearly while the two corrections to the identity stay bounded. [Strict twist](../../PlasmaLean/Design/CircularSixOrder.lean) determines the sign of the vertical gap from the sign of the rotation change and the twist orientation.

The result concerns section curves for each fixed normalized magnetic field. Spatial suspension, estimates across parameters and pressure matching remain open.

## Analytic invariant curves at nearby retained rotations

[The construction](../../PlasmaLean/Design/CircularSixConstruction.lean) gives local persistence for both normalized pressure returns. For each fixed admissible field and positive arithmetic constant, [the precise statement](../../PlasmaLean/Design/CircularSixLocal.lean) covers every sufficiently close shift whose ratio to two pi obeys the retained inequalities of exponent six. It supplies a common complex strip and a real position and tangent bound proportional to the change from the central shift.

[The iteration](../../PlasmaLean/Design/CircularSixRun.lean) halves the strip losses at each step and reduces the error allowance by a factor of $2^{34}$. The proof tracks the complex neighbourhood and the real displacement separately. [The limit](../../PlasmaLean/Design/CircularSixLimit.lean) solves the return equation exactly. A late iterate has a tube containing each limiting point, so the return is continuous there.

The estimate compares each solution with the central curve. Pairwise dependence on parameters, the side of displacement, suspension to a spatial torus and pressure matching remain open.

## One quadratic correction for rotations of exponent six

[The correction theorem](../../PlasmaLean/Design/CircularSixStep.lean) uses the local intersection property to remove the mean obstruction after updating a trial. It assumes the trial, analytic frame, reality and size bounds stated there. The rotation divided by two pi must satisfy the retained inequalities of exponent six.

[Fourier division](../../PlasmaLean/Design/CircularSixInverse.lean) costs seven inverse powers of the strip loss for the solution and eight for its derivative. [Two successive solves](../../PlasmaLean/Design/CircularSixPair.lean) give the normal and tangential corrections. With strip loss $3\sigma$ and $D=\sigma^4/10000$, the new normalized error is bounded by a fixed coefficient times $e^2/D^8$. The position and tangent estimates cost at most a constant times $e/D^5$.

Iteration requires a schedule controlling both losses and a limit inside the magnetic chart. Displacement, suspension and pressure matching remain separate steps.

## Intersection of nearby trial curves with their magnetic returns

[The two-branch result](../../PlasmaLean/Design/CircularPersistIntersection.lean) supplies an intersection estimate for each fixed normalized magnetic return. The radius and slope bound work for every real analytic trial in the specified neighbourhood and every target shift. They can depend on the field.

[Action preservation](../../PlasmaLean/Design/CircularPersistHomotopy.lean) uses a vertical primitive of magnetic area based at the invariant graph. Integrating along a homotopy from that graph to the trial cancels the two periodic edges. The determinant law identifies the two area integrals, and both base actions vanish. [Equal actions force intersection](../../PlasmaLean/Design/CircularPersistMeet.lean) because two disjoint increasing graphs would be strictly ordered in the primitive coordinate.

[The trace estimate](../../PlasmaLean/Design/CircularPersistData.lean) controls angular monotonicity before and after return and converts one intersection into the graph bound for the correction step. This leaves the iteration for the required frequencies, separation of a displaced graph, suspension and pressure matching open.

## Complex estimates for nearby rotations of each selected field

[The construction](../../PlasmaLean/Design/CircularPersistComplex.lean) gives [complex trial data](../../PlasmaLean/Design/CircularPersistPrepared.lean) for each matching normalized field on either pressure branch. The analytic lift, the reciprocal magnetic density and the parametrization extend near the central graph. The exact return identity holds on a complex strip. Changing the target angular shift introduces an error bounded by a constant times the absolute change, on that same strip.

[Uniform estimates](../../PlasmaLean/Design/CircularPersistPrepare.lean) cover nearby trial curves satisfying the stated derivative, position and residual bounds. They include the complex weighted Jacobian law, derivative bounds for the return and density, and a positive lower bound on the norm of the mean shear. Each strip and its constants may depend on the chosen field. The theorem fixes them before varying the target shift.

These are hypotheses for a correction step. The graph intersection argument, correction estimates for the required frequencies, convergence to a displaced graph and the pressure matching on the displaced torus remain to be verified.

## Exact angular shifts for the two analytic graph parametrizations

[The simultaneous construction](../../PlasmaLean/Design/CircularPersistExact.lean) selects both physical windings within a quarter turn of the outer seed winding. In the seed chart each angular translation is exactly 2π(k − x) for its physical winding x and the original integer k. The normalized translation satisfies the same Diophantine bound as x. The periodic graph height is analytic.

[The orientation calculation](../../PlasmaLean/Design/CircularPersistReversed.lean) uses the meridional slice at azimuth zero. Its section parameter is the negative of the poloidal label. Reversing the inverse winding label and composing with the phased seed graph gives an increasing analytic degree-one coordinate L with analytic inverse and 1/4 ≤ L′ ≤ 3. [The lift bound](../../PlasmaLean/Design/CircularPersistBound.lean) adds the seed distortion of at most π, the perturbation of less than one radian and a shift difference of less than π/2. This puts the error strictly inside one turn, allowing the integer ambiguity to be removed.

[The exact conjugacy](../../PlasmaLean/Design/CircularPersistMarked.lean) holds on the central graph. The estimates do not yet construct a nearby invariant graph at a different winding or show period matching on a displaced torus.

## Prescribed irrational rotations on the central graph

[The construction](../../PlasmaLean/Design/CircularPersistDynamics.lean) connects the actual returns to the two prescribed irrational winding labels. For each normalized field satisfying its collar bounds and trace identity, [CentralBranch](../../PlasmaLean/Design/CircularPersistCentral.lean) gives a regular analytic parametrization of the full outer section curve, injective modulo one turn. The physical return adds 2π times the prescribed winding to this parameter.

[Inverting the winding label](../../PlasmaLean/Design/CircularPersistLabels.lean) gives a global analytic change of coordinates on the torus. The straight lines in these coordinates [solve the field-line equation](../../PlasmaLean/Design/CircularPersistMotion.lean), so the conjugacy follows from uniqueness over the full turn. In the section chart each lifted map sends the central graph onto itself by an increasing degree-one homeomorphism.

The two parametrizations may differ. The lift integer and the orientation relating the physical winding label to the chart angle need separate accounting. Neither the central graph nor the common section band supplies a distinct second pressure interface.

## Invariant magnetic area on a fixed periodic band

[The simultaneous construction](../../PlasmaLean/Design/CircularPersistAnnulus.lean) supplies a continuous periodic graph whose section image is the whole outer seed curve. A single radius chosen before the pressure drops gives the open band |I − f(x)| < r. Both normalized branches have analytic, degree-one, strictly twisting lifts on this band. Each lift is injective with positive Jacobian and has an analytic inverse on its open image.

[The physical flux identity](../../PlasmaLean/Design/CircularPersistConserve.lean) follows from the variational equation and cylindrical divergence along each orbit. In lifted coordinates the density is the azimuthal component times the chart determinant, multiplied by the determinant at one reference point to fix the sign. [The area theorem](../../PlasmaLean/Design/CircularPersistPreserve.lean) proves positivity and analyticity on the band and its image, periodicity and the exact weighted Jacobian identity.

The theorem does not require the image to equal the band. Its width measures action in a section chart. The pressure sheets still coincide in physical space. Establishing a displaced invariant torus with the required periods remains open.

## Strict twist for both normalized pressure branches

[The construction](../../PlasmaLean/Design/CircularPersistTwisting.lean) fixes an open set in the lifted section chart whose image covers the entire outer seed section curve. It chooses a sign and a strictly positive lower bound for the signed angular derivative with respect to the action. For any prescribed pressure drops and arbitrarily large minimum amplitude, the selected scale makes both normalized vacuum returns satisfy this same bound there. [BranchTwist](../../PlasmaLean/Design/CircularPersistApply.lean) applies to every vacuum field satisfying the respective collar estimates in SeparatedTraces.

[The lifted section](../../PlasmaLean/Design/CircularPersistGraph.lean) lies strictly inside the action strip before and after return. Local analytic inverses transfer the angular derivative by the chain rule and joint dependence on field and launch. [Uniqueness](../../PlasmaLean/Design/CircularPersistGlue.lean) within one radian of the seed lift gives a single degree-one lift analytic on the chosen open set. Compactness makes the field tolerance uniform.

These estimates concern real coordinates. A fixed complex domain with uniform analytic bounds, a displaced invariant torus and period matching on that torus still require proofs.

## Uniform control of the magnetic return and its derivative

[The construction](../../PlasmaLean/Design/CircularPersistConstruction.lean) retains a section witness for the outer seed torus. On a fixed closed neighborhood of its full section curve, the magnetic return and its first derivative vary uniformly with the vacuum field in the real C¹ topology on the smaller of the two physical collars. The neighborhood is chosen before the error tolerance. The nearby returns are real analytic and their trajectories stay inside the collar with positive angular speed through both ends of the turn.

[The flow argument](../../PlasmaLean/Design/CircularPersistJoint.lean) translates each seed orbit to zero, uses a bounded auxiliary equation to construct nearby paths and proves that they solve the original equation. The variational equation gives a limiting derivative. Applying the same proof to the constant family identifies that limit with the seed derivative. [Compactness](../../PlasmaLean/Design/CircularPersistUniform.lean) gives uniform estimates.

The theorem gives a field tolerance and separately retains the two pressure branch bounds. For fixed pressures the bounds tend to zero with increasing field scale. No quantitative return rate or common complex strip follows here. Transferring twist and constructing a distinct second interface remain open.

## Pointwise separation of both pairs of traces

[The construction](../../PlasmaLean/Design/CircularAngleConstruction.lean) gives a constant \(g>0\) before the pressures or amplitude are chosen. At every point of the common torus, the normalized middle field \(V\) satisfies \(\|V-lB\|,\|V-lW\|\ge gu^2\) for every real \(l\), where \(B\) is the seed and \(W\) the total-jump field. Here \(u^3=\mu(P-Q)/L^2\). The [total branch](../../PlasmaLean/Design/CircularAngleTotal.lean) has its own fixed collar with field and derivative errors bounded by a constant times \(\mu(P-H)/L^2\).

The proof uses [irrational averaging](../../PlasmaLean/Design/CircularAngleAverage.lean). The normalized potential difference has small derivative along the seed flow by the pressure law. Horizontal finite differences change little along a fixed finite segment of that flow. Uniform density of those segments and a Lipschitz bound give [pointwise control](../../PlasmaLean/Design/CircularAnglePointwise.lean) of the poloidal derivative by its period. Projecting perpendicular to the seed gives the first separation estimate. The total branch is close enough to the seed to preserve the second estimate. This argument does not require the sharper Taylor expansion in the paper. Moving the second sheet to enclose a positive-width shell remains open.

## Uniform vacuum control for the constructed intermediate field

[The combined theorem](../../PlasmaLean/Design/CircularScaledConstruction.lean) fixes a positive collar radius and a constant \(N\) before choosing pressures, current tolerance or amplitude threshold. At the coincident interfaces write \(u^3=\mu(P-Q)/L^2\). On that entire collar the normalized intermediate vacuum field \(V\) satisfies \(\|V-B\|,\|DV-DB\|\le Nu^2\) relative to the seed \(B\). The two circulation jumps cancel exactly and the windings remain separated on the same torus.

[Rescaling the Newton schedule](../../PlasmaLean/Design/CircularScaledBudget.lean) multiplies step \(n\) by \(a^{2^n}\), preserving the strip widths. [Period uniqueness](../../PlasmaLean/Design/CircularScaledUnique.lean) lets the smaller iteration realize the selected period. Taking \(a\) proportional to \(u^2\), the [analytic inverse](../../PlasmaLean/Design/CircularScaledInverse.lean) and [normalized potentials](../../PlasmaLean/Design/CircularScaledNormalized.lean) supply the uniform surface data for [the common collar](../../PlasmaLean/Design/CircularScaledCollar.lean). The proof still needs a distinct invariant second surface with exact cancellation and a pointwise angle estimate.

## A common vacuum collar from uniform analytic data

[The uniform extension theorem](../../PlasmaLean/Design/CircularUniformWinding.lean) takes an embedded analytic torus \(K\), a vacuum seed \(B\) with immersed seed data, winding traces \(X_i\) and nonzero scales \(s_i\). Assume the normalized differences \((X_i-B\circ K)/s_i\) have [common bounded complex lifts](../../PlasmaLean/Design/CircularUniformCauchyReal.lean) locally around each parameter point. Then all traces extend to vacuum fields \(V_i\) on the same positive metric thickening of the whole torus. Both \(\|V_i-B\|\) and \(\|D V_i-D B\|\) are bounded there by \(C|s_i|\), with one constant independent of the index.

The proof controls the analytic evolution and its derivatives, passes through [fixed immersion charts](../../PlasmaLean/Design/CircularUniformImmersion.lean) and [glues the whole family](../../PlasmaLean/Design/CircularUniformCollar.lean). Applying it at the winding separation scale still requires deriving the normalized complex bounds from the Newton traces. The existence of a distinct second sheet remains open in Lean.

## Exact current cancellation on a common torus

[The coincident construction](../../PlasmaLean/Design/CircularCoincidentConstruction.lean) realizes the two pressure laws for \(P>Q>H\) at an arbitrarily large common amplitude. On the outer seed torus the two meridional circulation jumps are exactly opposite at every azimuth, each nonzero and below any prescribed positive tolerance after division by \(\mu\). Both intermediate and total traces have analytic vacuum extensions.

Write \(u^3=\mu(P-Q)/L^2\) and \(t=\mu(P-H)/L^2\). The total winding moves by less than \(Kt\) from the seed, and the two trace windings differ by between \(u^2/2\) and \(3u^2\). The [two laws](../../PlasmaLean/Design/CircularCoincidentJump.lean) hold on one torus. Separate weak equilibria share the seed field. A positive-width shell and pointwise angle separation still require proof.

## A prescribed pressure jump with arbitrarily small nonzero current

[The first sheet](../../PlasmaLean/Design/CircularCurrentConstruction.lean) is a weak equilibrium at the outer seed torus for any prescribed pressures \(P>Q\) and \(\mu>0\). Given a current tolerance \(\tau>0\) and amplitude threshold \(M\), the construction gives \(L>M\), \(L>0\), zero inner circulation and \(0<|2\pi L\beta/\mu|<\tau\) on the outer side. The weak equilibrium extends through the core and a vacuum collar.

[The scaling proof](../../PlasmaLean/Design/CircularCurrentScale.lean) takes \(u=v^2\), \(L=\sqrt{\mu(P-Q)}/v^3\). Then \(L^2u^3=\mu(P-Q)\) and \(|\beta|<Cv^4\), so the physical current tends to zero with \(v\). This first sheet still needs a compatible second interface for the continued field to cancel the current.

## Nonzero circulation and three-region force balance

[The construction](../../PlasmaLean/Design/CircularWindingConstruction.lean) gives a branch on each of two analytic seed tori. For every sufficiently small \(u>0\), the normalized pressure drop is \(u^3\). The winding moves by between \(u^2\) and \(2u^2\) in the direction of the original winding. The poloidal period coefficient \(b\) has that same sign and satisfies \(cu^2<|b|<Cu^2\) for fixed positive constants. Scaling the field by \(L\) gives circulation \(2\pi Lb\). Each trace has a unique vacuum continuation on a collar whose thickness may depend on \(u\).

[The three-region theorem](../../PlasmaLean/Design/CircularStressStack.lean) proves weak magnetic and stress balance given a common vacuum field on a neighborhood of the closed middle shell, tangency and the two jump laws. The branches above start independently from the seed field. Constructing a second interface for the continued field and cancelling the current remain open.

## Weak force balance for prescribed pressure jumps

[The construction](../../PlasmaLean/Design/CircularStressConstruction.lean) takes any three strictly decreasing pressures and a positive permeability. It gives separate single-sheet equilibria for the two successive pressure differences using one arbitrarily large amplitude. Each is defined throughout its core and an open collar. [Poloidal circulation](../../PlasmaLean/Design/CircularStressPeriod.lean) vanishes on both sides of each sheet.

A compactly supported vector field tangent to the torus [preserves its core](../../PlasmaLean/Design/CircularStressInvariant.lean) under the flow. [Differentiation of the enclosed volume](../../PlasmaLean/Design/CircularStressIntegral.lean) then gives zero integral of its divergence. Applying this fact to a localized difference of fluxes proves [the weak jump formula](../../PlasmaLean/Design/CircularStressWeak.lean). Both the magnetic field jump and each stress row jump are tangent, so [both distributional equations](../../PlasmaLean/Design/CircularStressBalance.lean) hold for compactly supported continuously differentiable tests.

[Positive dilation and intersection](../../PlasmaLean/Design/CircularStressPair.lean) preserve right density one at zero and permit a common amplitude. Each construction still uses the original seed inside its own interface. A two-sheet equilibrium needs the field continued across the first sheet to serve as the inside field at the second.

## Unique analytic vacuum fields around both tori

[The collar theorem](../../PlasmaLean/Design/CircularCollarConstruction.lean) extends each analytic trace to a vacuum field on a positive metric thickening of its entire embedded torus. The field is analytic there and unique among vacuum fields on that neighbourhood with the same trace. Both surfaces use the same set of normalized drops of density one at zero.

[Descent through the torus quotient](../../PlasmaLean/Design/CircularCollarDescent.lean) ensures agreement with every representative of each nearby surface point. [Local uniqueness](../../PlasmaLean/Design/CircularCollarUnique.lean) propagates equality from a surface patch to a connected intersection. When [two half-radius balls overlap](../../PlasmaLean/Design/CircularCollarBalls.lean), one centre lies inside both original balls. The two local fields therefore agree on the overlap. [Compactness](../../PlasmaLean/Design/CircularCollarTorus.lean) supplies a positive radius after gluing.

The two continuations use separate traces against the original seed. Their radii may depend on the drop. A single field satisfying both faces of a plasma annulus requires additional matching.

## Local vacuum extension at every point of both pressure interfaces

[The local vacuum theorem](../../PlasmaLean/Design/CircularCauchyConstruction.lean) gives a vacuum germ at every point of both tori for every selected drop. Its restriction to the nearby surface agrees with the full analytic trace. [The immersion theorem](../../PlasmaLean/Design/CircularCauchyImmersion.lean) applies more generally to an analytic surface with a locally exact tangential one-form.

In graph coordinates two curl equations and the divergence equation determine the derivative across the surface. [The Cauchy series](../../PlasmaLean/Design/CircularCauchySolve.lean) converges by shrinking the tangential domain in equal steps for each coefficient. A geometric bound permits termwise differentiation. [The real equation](../../PlasmaLean/Design/CircularCauchyReal.lean) follows by extending the analytic data and coefficients and taking real parts.

[The third curl component](../../PlasmaLean/Design/CircularCauchyVacuum.lean) vanishes on the graph by symmetry of second derivatives and stays constant along vertical segments. This proves all vacuum equations locally. Gluing around a torus and matching across an annulus remain separate steps.

## Analytic tori and common pressure drops for one vacuum field

[The construction](../../PlasmaLean/Design/CircularSmoothConstruction.lean) gives two analytic tori for the same harmonic vacuum seed for every tolerance between zero and one. [JointDrops](../../PlasmaLean/Design/CircularGermPair.lean) supplies a common measurable set of positive normalized drops of right density one at zero. For each such t, each surface carries a tangent analytic field X with squared norm equal to the seed squared norm plus 2t and an irrational winding in its retained patch.

[Fourier truncation](../../PlasmaLean/Design/CircularSmoothScalar.lean) at n modes with σ = 1/(n+1) gives real error of order σ¹². The series and its derivative approximate the real graph uniformly on strips of width parameter 32σ. [Hadamard interpolation](../../PlasmaLean/Design/CircularSmoothStrip.lean) transfers the twelfth-order residual on the real axis and a uniform bound on the wider strip to a ninth-order bound on the strip of width parameter 7σ. [The analytic circle theorem](../../PlasmaLean/Design/CircularSmoothCircle.lean) now applies to both sections without any approximation hypothesis.

Each trace uses the original vacuum field on its own surface. The theorem leaves open continuation and the compatibility of the two faces of an intervening vacuum annulus.

## Uniform complex tubes for both selected graphs

[The reduction for both pressure interfaces](../../PlasmaLean/Design/CircularTubeReduction.lean) supplies periodic complex extensions and positive approximation tolerances for the two selected graphs. [Power series and uniqueness](../../PlasmaLean/Design/CircularTubeScalar.lean) give the extensions locally at each real point of analyticity. [The determinant identity](../../PlasmaLean/Design/CircularTubeLaw.lean) follows by continuing the real density law.

[One radius and one set of bounds](../../PlasmaLean/Design/CircularTubeBounds.lean) work along the entire graph by compactness modulo its period. The exact graph equation puts the return and shifted trial curve in a common ball where the derivative of the reciprocal density controls its variation.

[The remaining approximation condition](../../PlasmaLean/Design/CircularTubeApproximation.lean) asks for analytic lifts on arbitrarily narrow strips of width parameter 7σ. They must stay within the given tolerance in position and derivative and have defect at most Cσ⁹. Subsequent vacuum matching remains open.

## The real twist controls average shear

[The new reduction](../../PlasmaLean/Design/CircularShearReduction.lean) removes separate shear and reality hypotheses for both return maps. On a compact fundamental rectangle the maximum derivative norm of the error is strictly below the absolute twist parameter. [Periodicity](../../PlasmaLean/Design/CircularShearTwist.lean) extends the resulting positive signed derivative bound c to the entire closed collar.

For a nearby real graph the angular derivative is positive. The vertical derivative enters the shear multiplied by the positive reciprocal density and divided by two angular derivatives. With geometric bound M the [signed shear](../../PlasmaLean/Design/CircularShearSign.lean) is at least c/M³ on the real axis, so its average cannot vanish. [One constant](../../PlasmaLean/Design/CircularShearUniform.lean) controls every trial for these fixed data.

[The remaining inputs](../../PlasmaLean/Design/CircularShearLocal.lean) include complex extensions with uniform geometric tube bounds and approximations with ninth-order residual. Vacuum matching remains open.

## Convergence on a common analytic strip

[The two-interface theorem](../../PlasmaLean/Design/CircularIterationReduction.lean) reduces analytic parametrization and joint pressure traces to [preparation](../../PlasmaLean/Design/CircularIterationPrepared.lean) of the two finite graphs. Preparation asks for uniform bounds near each graph and analytic approximations on arbitrarily narrow strips of width parameter 7σ with residual at most Cσ⁹ and room for the corrections in both position and slope.

[The startup estimate](../../PlasmaLean/Design/CircularIterationStartup.lean) supplies the initial smallness inequalities. [Successive corrections](../../PlasmaLean/Design/CircularIterationRun.lean) halve the excess strip width and reduce the allowed residual by a factor of 1,024 per step. [Convergence](../../PlasmaLean/Design/CircularIterationConverge.lean) on the common strip of width parameter σ yields the exact analytic circle. The neighbourhood estimates, approximations and subsequent vacuum matching remain open.

## A quadratic step from bounds on the analytic return

[The improvement theorem](../../PlasmaLean/Design/CircularFrameImprove.lean) constructs the next real periodic lift on a narrower strip. The inputs include [geometric bounds](../../PlasmaLean/Design/CircularFrameGeometry.lean) on the curve and reciprocal density, the complex determinant law, a second derivative estimate throughout a tube and [bounds on the shear and residual](../../PlasmaLean/Design/CircularFrameBands.lean).

[Cauchy estimates and the area identity](../../PlasmaLean/Design/CircularFrameColumns.lean) control both frame columns. The [quadratic Taylor bound](../../PlasmaLean/Design/CircularFrameRemainder.lean) follows on each correction segment. [Derivative control](../../PlasmaLean/Design/CircularFrameClose.lean) on a smaller strip keeps the real trace close to the [reference graph](../../PlasmaLean/Design/CircularFrameReference.lean). A margin of one quarter suffices for the intersection argument. The normalized next error is bounded by a constant times $e^2/\sigma^8$.

The step requires an initial analytic approximation and uniform geometric bounds along the iteration. Neither their existence nor convergence to the analytic circles follows from this single step.

## Graph intersection bounds the full corrected defect

[One quadratic correction](../../PlasmaLean/Design/CircularCorrectionQuadratic.lean) gives a normalized error at most $C_*e^2/\sigma^8$ under explicit assumptions. The argument estimates the normal mean after updating the graph.

[Cancellation](../../PlasmaLean/Design/CircularCorrectionIdentity.lean) leaves a defect $R=mN+E$, where $m$ is the discarded normal mean and $N$ the vertical frame column. Suppose $\|E\|\le\varepsilon$. At a [graph intersection](../../PlasmaLean/Design/CircularCorrectionHit.lean), the angular mismatch has size at most $\varepsilon$. If the graph slope is bounded by $L$, the action mismatch there is at most $L\varepsilon$. Consequently $\|mN\|$ there is at most $(1+L)\varepsilon$. If the normal column on the strip is bounded by $W$ times its norm at any real point, the [full error](../../PlasmaLean/Design/CircularCorrectionMean.lean) is bounded by $(1+W(1+L))\varepsilon$.

[The real graph criterion](../../PlasmaLean/Design/CircularCorrectionTrace.lean) uses agreement of the return maps, periodicity, action bounds and derivative inequalities. [The step estimate](../../PlasmaLean/Design/CircularCorrectionEstimate.lean) requires control of the two frame columns and Taylor remainder. Establishing these hypotheses at every step and proving convergence to analytic graphs remain open.

## Analytic corrections for the discrete rotation equation

For the selected shift $\Omega$ put $\gamma=s^2|\tau|/(4\pi)$. The [signed divisor estimate](../../PlasmaLean/Design/CircularRotationDivisor.lean) and [summable majorants](../../PlasmaLean/Design/CircularRotationMajor.lean) give a [zero-mean inverse](../../PlasmaLean/Design/CircularRotationInverse.lean) of $v(z+\Omega)-v(z)=f(z)$ for centred periodic data. For a strip loss $\sigma$ the respective bounds on $v$ and its derivative are $48\|f\|/(\gamma\sigma^2)$ and $384\|f\|/(\gamma\sigma^3)$.

[The triangular system](../../PlasmaLean/Design/CircularRotationPair.lean) first removes the mean of the normal forcing, then chooses the free normal constant so that the tangential equation is solvable. [The scaled estimate](../../PlasmaLean/Design/CircularRotationScaled.lean) assumes forcing bounded by $\gamma e$, shear bounded by $\gamma K$ and absolute mean shear at least $\gamma/K$. The normal and tangential corrections cost two and four powers of the inverse strip loss, respectively. Their derivatives cost one additional power.

The conditional defect estimate above uses graph intersection. Convergence still requires proof. The linear solve alone gives no estimate on the omitted normal mean.

## Exactness on both invariant graph collars

[The two-interface reduction](../../PlasmaLean/Design/CircularExactGerm.lean) proves exactness on the cylinder $5/4<I<19/4$ in each set of lifted coordinates. The [scale bound](../../PlasmaLean/Design/CircularGraphCollar.lean) $s^2|\tau|<1/4$ keeps the image in $1<I<5$. Both invariant graphs lie in $3/2\le I\le9/2$.

Integrating the density vertically from $I=3$ gives a [differentiable periodic function](../../PlasmaLean/Design/CircularDensityPrimitive.lean) $B$. For $\beta=B\,dx$, we have $d\beta=-\rho\,dx\wedge dI$. The determinant law implies that $T^*\beta-\beta$ is [closed](../../PlasmaLean/Design/CircularPullForm.lean). The [Poincaré lemma on the lifted collar](../../PlasmaLean/Design/CircularCollarExact.lean) gives a potential. Its increment after one turn is [constant](../../PlasmaLean/Design/CircularPeriodicPotential.lean) and [vanishes on the graph](../../PlasmaLean/Design/CircularGraphPeriod.lean) by translation invariance of the period integral.

The potential therefore descends to the cylinder. Analytic regularity of the graphs and vacuum continuation remain open.

## A preserved analytic density for both lifted return maps

[The joint construction](../../PlasmaLean/Design/CircularDensityGerm.lean) now provides positive analytic densities periodic in angle on $1<I<5$. Each satisfies $\rho(Tx)\det DT(x)=\rho(x)$ whenever both points belong to the strip.

Write $C$ for the section coordinates and $w$ for the magnetic section weight. The [signed density](../../PlasmaLean/Design/CircularLiftDensity.lean) is $D=(w\circ C)\det DC$. The [polar Jacobian](../../PlasmaLean/Design/CircularPolarDet.lean) is $AB/2$ and [the chart Jacobian](../../PlasmaLean/Design/CircularSectionDet.lean) never vanishes. Differentiating the local conjugacy transfers the magnetic flux identity. [Connectedness](../../PlasmaLean/Design/CircularDensitySign.lean) makes $D(0,3)D(x)$ positive everywhere on the strip.

Both graphs lie in the interior and map to themselves. The [weighted frame equation](../../PlasmaLean/Design/CircularDensityFrame.lean) follows there with nonzero integrated shear. Exactness follows from the collar result above. Analytic regularity and vacuum continuation remain open.

## One analytic germ per invariant graph

[The graph reduction](../../PlasmaLean/Design/CircularGraphGerm.lean) gives exact invariant graphs for both sections. The [stage limit](../../PlasmaLean/Design/CircularStageLimit.lean) retains the half-Lipschitz angular correction and half-unit action displacement. Thus $1/2\le H'\le3/2$ and $3/2\le I\le9/2$. [The divisor estimate](../../PlasmaLean/Design/CircularGoodDivisors.lean) holds at exponent two for all nonzero signed modes.

[The shear integral](../../PlasmaLean/Design/CircularGraphShear.lean) is nonzero for every positive continuous weight. [The graph frame](../../PlasmaLean/Design/CircularGraphFrame.lean) has the claimed triangular derivative provided the linearized return preserves the corresponding weighted area along the graph. The lifted density theorem above supplies this hypothesis.

[Propagation](../../PlasmaLean/Design/CircularGraphPropagation.lean) carries one analytic germ forward by the analytic return. For any target parameter, the backward irrational orbit meets that open set of germs modulo a period. The resulting global analyticity gives both analytic interfaces and the common pressure conclusion if one germ exists on each graph.

Theorem 50 of [González-Enríquez and de la Llave](https://empslocal.ex.ac.uk/people/staff/mag208/publications/GdlL07.pdf) motivates looking for a regularity upgrade at fixed scale. The arithmetic and slope estimates alone do not establish its geometric and analytic hypotheses. Existence of the germs and vacuum continuation remain open.

## Analytic twist errors and transfer of translated circles

[The two-section reduction](../../PlasmaLean/Design/CircularCircleReduction.lean) produces the exact twist errors and rotation labels used for both tori. Each equation has a translated $C^{17}$ solution. The [chart construction](../../PlasmaLean/Design/CircularRotatingSections.lean) applies the graph estimate to constant actions to cover the entire closed real strip. The inverse chart is analytic there at the scaled polar points. The [normalized error](../../PlasmaLean/Design/CircularStripAnalytic.lean) is real analytic for $1<I<5$ by [local recovery of the angle and action](../../PlasmaLean/Design/CircularPolarUnwrap.lean).

For any analytic solution with strictly increasing angular lift and the stated action bound, [graph intersection](../../PlasmaLean/Design/CircularTranslatedAnalytic.lean) eliminates the action translation. [Transfer in the retained chart](../../PlasmaLean/Design/CircularCircleTransfer.lean) gives an analytic physical comparison curve. Two such solutions imply analytic parametrizations of both original tori and common pressure drops.

The finite solutions have yet to be upgraded or replaced by analytic ones. Pointwise real analyticity alone gives no uniform complex estimates as the scale tends to zero. Vacuum continuation remains open.

## Analytic magnetic flow and the full return map

[The revised construction](../../PlasmaLean/Design/CircularPicardConstruction.lean) proves analytic dependence on launch and time. Add the clock to the state and solve $g(t)=y+h\int_0^t V(g(u))\,du$ on continuous paths. The [power series](../../PlasmaLean/Design/CircularPicardSeries.lean) acts pointwise with no increase in coefficient norms. [Integration](../../PlasmaLean/Design/CircularPicardIntegral.lean) is bounded linear. At $h=0$ the path derivative of the residual is the identity, so [analytic inversion](../../PlasmaLean/Design/CircularPicardInverse.lean) gives a [local analytic step](../../PlasmaLean/Design/CircularPicardSolution.lean).

[Uniqueness](../../PlasmaLean/Design/CircularPicardMatch.lean) identifies this step with the prescribed trajectory for either sign of the increment. [Propagation](../../PlasmaLean/Design/CircularPicardJoint.lean) covers the interior. A [final short step](../../PlasmaLean/Design/CircularPicardEndpoint.lean) reaches the endpoint. The [return map extends holomorphically](../../PlasmaLean/Design/CircularPicardComplex.lean) near each launch in the open domain.

The common pressure result still requires analytic comparison curves for both sections. Vacuum continuation remains open.

## Identifying an analytic comparison curve

[The section construction](../../PlasmaLean/Design/CircularRigidConstruction.lean) retains the twist charts and section curves used to make both tori. It proves the common pressure conclusion given joint analytic dependence along the flow and an analytic comparison curve in each chart. The conclusion concerns separate surface traces.

* [The finite section](../../PlasmaLean/Design/CircularRotatingSections.lean) has a degree-one lift in the action strip $[1,5]$. [Nonvanishing twist](../../PlasmaLean/Design/CircularRigidDerivative.lean) gives injectivity of the returned angle in action by Rolle’s theorem. [The small angular displacement](../../PlasmaLean/Design/CircularRigidNear.lean) and [periodicity](../../PlasmaLean/Design/CircularRigidInteger.lean) remove the integer ambiguity in each lifted return equation.
* Let $X$ and $H$ be degree-one angular lifts with $H$ strictly increasing. The continuous function $d=H^{-1}\circ X-\mathrm{id}$ is periodic. At a minimum and a maximum of $d$, the difference $d(a+\Omega)-d(a)$ has opposite weak signs. [An intermediate zero](../../PlasmaLean/Design/CircularRigidPhase.lean) gives parameters where the angles agree both initially and after the return. [Twist](../../PlasmaLean/Design/CircularRigidTwist.lean) identifies the actions. [Density of irrational turns](../../PlasmaLean/Design/CircularRigidOrbit.lean) gives equality of the entire curves up to a phase translation.
* The [comparison hypothesis](../../PlasmaLean/Design/CircularRigidWitness.lean) asks for a periodic analytic physical section with the same rotation and a strictly increasing angular lift in the retained chart. The original section only needs a continuous degree-one angular lift for the uniqueness argument.
* The [angular differential equation](../../PlasmaLean/Design/CircularRigidSpeed.lean) is analytic along the selected launches. [Joint analytic dependence](../../PlasmaLean/Design/CircularRigidArcs.lean) of its solutions follows from [the flow theorem](../../PlasmaLean/Design/CircularPicardFlow.lean). [Suspension and integer relabelling](../../PlasmaLean/Design/CircularRigidSweep.lean) preserve analyticity across the angular seam.

Producing the comparison curves remains open in Lean, as does the passage from boundary traces to a vacuum field.

## Two Diophantine tori and exact analytic pressure traces

[The common construction](../../PlasmaLean/Design/CircularGermConstruction.lean) produces a circular vacuum field with two separated irrational field tori, nested cores, the current-free transform condition and finite-time width bounds for two species. The two windings have quantitative Diophantine bounds. **If both angular parametrizations are real analytic**, the same two surfaces admit [exact analytic traces](../../PlasmaLean/Design/CircularGermPair.lean) for a common measurable set of positive normalized pressure drops of density one at zero.

* [The section construction](../../PlasmaLean/Design/CircularIrrationalTorus.lean) retains the frequency and integer relabelling. A [chord estimate](../../PlasmaLean/Design/CircularGermFrequency.lean) gives the winding inequality, which survives [reversal and an integral shift](../../PlasmaLean/Design/CircularGermSmall.lean).
* [Complexifying a real Taylor coefficient](../../PlasmaLean/Design/CircularGermJet.lean) increases its norm by at most $2^n$ in degree $n$. [Local extensions](../../PlasmaLean/Design/CircularGermLocal.lean) agree on overlaps by [one-variable uniqueness](../../PlasmaLean/Design/CircularGermUnique.lean) along the line through the real part in the imaginary direction. This [preserves periods](../../PlasmaLean/Design/CircularGermExtension.lean) and gives an [analytic lift](../../PlasmaLean/Design/CircularGermLift.lean) after restoring the affine increment.
* [The immersed seed](../../PlasmaLean/Design/CircularGermImmersion.lean) requires an analytic periodic immersion, an analytic primitive with zero poloidal increment, positive azimuthal speed and the tangent and dual identities. The [induced inverse metric](../../PlasmaLean/Design/CircularGermGeometry.lean) supplies the surface equations. On a [circular torus](../../PlasmaLean/Design/CircularGermTorus.lean), the polynomial potential and the azimuthal angle supply the primitive.
* The [output field](../../PlasmaLean/Design/CircularGermTrace.lean) is periodic, analytic and tangent. Its dual is the derivative of the selected potential. Its squared norm is exactly the seed squared norm plus $2t$. The two [sets of drops intersect with density one](../../PlasmaLean/Design/CircularGermIntersection.lean).

The seed tori in Lean still have finite differentiability. Proving real analyticity of the parametrizations and extending the surface fields into vacuum collars remain open. The thermal estimates refer to the scaled seed field.

## Constructing the complex neighbourhood from surface data

[Surface.selection](../../PlasmaLean/Design/CircularSlitSelection.lean) starts with [periodic analytic surface data](../../PlasmaLean/Design/CircularSlitSurface.lean) and a Diophantine winding. Let $p,q$ be the derivatives of the initial potential and $a,b,c$ the inverse metric entries. The equations at zero pressure drop are
\[
 ap^2+2bpq+cq^2=e,\qquad bp+cq>0,\qquad ap+bq=\omega(bp+cq).
\]
The output is a measurable set of positive pressure drops of density one at zero. Each has an analytic potential of zero poloidal period and an analytic straightening coordinate. Azimuthal speed has one positive lower bound for the whole set.

* The first two equations put the discriminant in the positive half-line on the real seed. [Complex differentiation](../../PlasmaLean/Design/CircularSlitDeriv.lean) on the slit plane gives the velocity and curvature. [The seed calculation](../../PlasmaLean/Design/CircularSlitBase.lean) proves that the real part of the twist is positive at the seed.
* [Open sets](../../PlasmaLean/Design/CircularSlitCover.lean) indexed by an integer bound the Jacobian, momentum, curvature and both residuals. The real part of the twist exceeds the reciprocal bound. [Compactness](../../PlasmaLean/Design/CircularSlitCompact.lean) gives one bound and one positive radius. [Translation](../../PlasmaLean/Design/CircularSlitNeighbourhood.lean) extends them to the entire strip. Taking twice the state radius inside this neighbourhood leaves room for Cauchy estimates.
* [Real balance](../../PlasmaLean/Design/CircularSlitSeed.lean) and [holomorphic uniqueness](../../PlasmaLean/Design/CircularSlitBalance.lean) give exact balance throughout the strip. [Preparation](../../PlasmaLean/Design/CircularSlitPrepare.lean) chooses the settings and verifies all complex hypotheses. [Uniform speed](../../PlasmaLean/Design/CircularSlitSpeed.lean) and [uniform continuity on bounded momentum bands](../../PlasmaLean/Design/CircularSlitUniform.lean) supply the remaining real estimates.

The periodic extensions of the coefficients near the real angles and the affine-periodic potential on a strip remain inputs. Constructing these data on the embedded torus and extending the resulting trace into a vacuum collar remain open.

## Positive azimuthal branch for an inverse metric

[MetricData.selection](../../PlasmaLean/Design/CircularMetricSelection.lean) specializes analytic selection to a periodic inverse metric with entries $a,b,c$ and squared seed speed $e$. Put $D=ac-b^2$, $E=e+2t$ and $\Delta=cE-Dp^2$. The [positive branch](../../PlasmaLean/Design/CircularMetricEnergy.lean) solves for the second momentum as $q=-H=(\sqrt{\Delta}-bp)/c$. The [curvature](../../PlasmaLean/Design/CircularMetricDeriv.lean) is $DE/\sqrt{\Delta}^3$.

* On $\Delta\ge r^2$ with $r>0$, [closed momentum fibres](../../PlasmaLean/Design/CircularMetricFibre.lean) are convex. [Compact bounds](../../PlasmaLean/Design/CircularMetricUniform.lean) for $0\le t\le 1$ give $cE\le B^2$ and $0<l\le DE\le L$. The [common domain](../../PlasmaLean/Design/CircularMetricDomain.lean) uses curvature bounds $l/B^3$ and $L/r^3$.
* If the seed azimuthal speed is at least $\delta>0$, [a small state neighbourhood](../../PlasmaLean/Design/CircularMetricMargin.lean) keeps $\Delta\ge(\delta/2)^2$ for all nonnegative pressures. This uses bounded seed momentum and uniform continuity of the zero-pressure discriminant on a bounded momentum band. [Complex restriction](../../PlasmaLean/Design/CircularMetricComplex.lean) then gives [real compatibility](../../PlasmaLean/Design/CircularMetricCompat.lean).
* [Selection with a domain predicate](../../PlasmaLean/Design/CircularPowerSelection.lean) preserves the lower bound on the selected graph. Writing $(v,w)=g^{-1}dF$, the [trace identity](../../PlasmaLean/Design/CircularMetricTrace.lean) gives $dF(v,w)=E$, $w\ge\delta/2$ and $dA(v,w)=\omega w$.

The result still requires a matching balanced complex seed, the complex tube estimates and a sufficiently small state radius. Identifying these data for the physical torus and proving the vacuum extension remain open.

## Analytic limiting graphs

[Seed.analytic_selection](../../PlasmaLean/Design/CircularPowerSelection.lean) strengthens the seed theorem under exactly the same hypotheses. Both the potential and the straightening label are real analytic on the entire angular cover. Analyticity here is in the angular variables for each selected pressure.

* [Derivative increments](../../PlasmaLean/Design/CircularPowerSteps.lean) are summable uniformly on the half-strip. The values converge pointwise, giving [complex differentiable limits](../../PlasmaLean/Design/CircularPowerLimit.lean). Their [constant increments](../../PlasmaLean/Design/CircularPowerPeriodic.lean) allow subtraction of the affine part. Compactness then bounds the periodic remainder on a narrower strip.
* For Fourier decay at width $s$ and a point inside width $s-\sigma$, the [multilinear coefficients](../../PlasmaLean/Design/CircularPowerMajor.lean) have norm at most $36 A 2^n/\sigma^{n+2}$. [Absolute summation](../../PlasmaLean/Design/CircularPowerSum.lean) on the ball of radius $\sigma/4$ identifies the power series with the Fourier sum. [Fourier recovery](../../PlasmaLean/Design/CircularPowerAnalytic.lean) proves analyticity locally throughout the strip.
* The [analytic inverse](../../PlasmaLean/Design/CircularPowerInverse.lean) and [composition](../../PlasmaLean/Design/CircularPowerGraph.lean) give analytic graph functions. [Selection](../../PlasmaLean/Design/CircularPowerFamily.lean) retains this extra conclusion.

## Pressure selection from a balanced seed

[The seed theorem](../../PlasmaLean/Design/CircularPrepareExistence.lean) requires a balanced seed with a Diophantine winding, [fixed neighborhood bounds](../../PlasmaLean/Design/CircularPrepareField.lean) at this winding and compatibility with the real Hamiltonian. It constructs the pressure schedule and the data for all steps of the iteration.

* The neighborhood hypotheses concern pressure, the two angles and the five state entries. They include periodic extensions, complex differentiability, agreement of the velocity with the momentum derivative, local bounds on both residuals and positive real part of the normalized twist at real angles for nearby complex states and pressures.
* [Substitution](../../PlasmaLean/Design/CircularPrepareSubstitute.lean), [mixed derivatives](../../PlasmaLean/Design/CircularPrepareMixed.lean), [the chain rule](../../PlasmaLean/Design/CircularPrepareChain.lean) and [pressure dependence](../../PlasmaLean/Design/CircularPrepareHol.lean) verify the [preparation hypothesis](../../PlasmaLean/Design/CircularPrepareData.lean).
* [The schedule](../../PlasmaLean/Design/CircularPrepareTune.lean) is uniform in a patch of windings. Changing the winding by at most one [increases the local residual bound](../../PlasmaLean/Design/CircularPrepareMove.lean) by at most the Jacobian bound plus the state radius. [Cauchy estimation](../../PlasmaLean/Design/CircularPrepareInitial.lean) gives the initial error bound $2B|t|/\rho+|\omega-\iota|$ with the enlarged bound $B$. Shrinking the two parameter ranges makes it sufficiently small.

The conclusion gives a real $C^1$ straightened graph with zero poloidal period for a measurable density-one set of drops. The physical seed, its Hamiltonian estimates and the vacuum collar still require verification.

## From a local hypothesis to the entire pressure iteration

[LocalFamily.select](../../PlasmaLean/Design/CircularLiftSelection.lean) constructs the approximating sequence and proves density-one pressure selection. The result is conditional on a seed, uniform constants, real compatibility and [preparation of one input](../../PlasmaLean/Design/CircularLiftIteration.lean) in a fixed neighborhood of the seed.

* [A geometric schedule](../../PlasmaLean/Design/CircularLiftSchedule.lean) exists for sufficiently small initial errors. Its widths retain at least half the initial strip. The sum of all displacement bounds is at most half the available state radius.
* The [corrected labels](../../PlasmaLean/Design/CircularLiftUpdate.lean) realize the five-component update. They retain the required periods, angular regularity, reality and pressure dependence. The exact zero-pressure seed [stays fixed](../../PlasmaLean/Design/CircularLiftFixed.lean).
* [Induction](../../PlasmaLean/Design/CircularLiftIteration.lean) keeps the states within the cumulative displacement bound. In particular the angular Jacobian stays within one quarter of one. [Restriction to real labels](../../PlasmaLean/Design/CircularLiftOrbit.lean) supplies the convergence theorem with the required sequences.

The local hypothesis still requires [data](../../PlasmaLean/Design/CircularLiftData.lean) at any admissible input. These include consistent derivatives, bounds on the momentum and twist, pressure dependence and local bounds on the residual maps. Deriving these facts from the physical Hamiltonian and constructing the analytic seed remain open in Lean.

## A nonlinear pressure step

[The one-step bound](../../PlasmaLean/Design/CircularTransportNext.lean) controls the updated energy residual, winding residual and normalized winding residual on the strip narrowed by $2\sigma$. When the three initial norms are bounded by $e$, the new bound is $2 C e^2/\sigma^{24}$ with [an explicit constant](../../PlasmaLean/Design/CircularTransportQuadratic.lean) independent of the error and strip loss.

* [First solve](../../PlasmaLean/Design/CircularTransportFirst.lean) for the zero-mean energy correction. The [period correction](../../PlasmaLean/Design/CircularTransportSecond.lean) centers the second equation, which determines the change of angle. Both solutions preserve [reality](../../PlasmaLean/Design/CircularTransportReal.lean) and [holomorphic dependence on pressure](../../PlasmaLean/Design/CircularTransportFamily.lean).
* [Linear cancellation](../../PlasmaLean/Design/CircularTransportCancel.lean) and the [Cauchy bound](../../PlasmaLean/Design/CircularTransportCauchy.lean) leave terms of size at most a constant times $e^2/\sigma^{12}$. The [five entries](../../PlasmaLean/Design/CircularTransportDelta.lean) of the state change by at most a constant times $e/\sigma^{12}$.
* [Taylor estimation](../../PlasmaLean/Design/CircularTransportBall.lean) along the complex line of the update squares that cost. With the old Jacobian within one quarter of one and the change at most one quarter, the new Jacobian has modulus at least one half.

The inputs include consistent values and derivatives, uniform strip bounds for the Jacobian and momentum, a lower bound on the mean twist, bounded holomorphic residual maps in a common state neighborhood and a small initial error. The induction above uses local analytic data throughout the prescribed neighborhood.

## Analytic inversion on two angles

[The cohomological equation](../../PlasmaLean/Design/CircularModeCohomology.lean) is solved on a complex strip for any bounded holomorphic periodic forcing $f$ of zero mean and retained frequency of exponent three. With $0<\sigma\le1$ smaller than the original strip width, the solution of $(\partial_u+\omega\partial_a)v=f$ on the strip narrowed by $\sigma$ satisfies
$$\|v\|\le 55296\,\|f\|/(\gamma\sigma^5),\qquad
\|Dv\|\le 884736\,\|f\|/(\gamma\sigma^6).$$

* [Shifting contours](../../PlasmaLean/Design/CircularModeShift.lean) bounds the Fourier coefficients. [Differentiation under the integral](../../PlasmaLean/Design/CircularModeParameter.lean) permits the second shift. [Reconstruction](../../PlasmaLean/Design/CircularModeExpand.lean) uses the real Fourier theorem twice and analytic continuation in each angle.
* [The divisor estimate](../../PlasmaLean/Design/CircularModeDivisor.lean) and [the lattice sum](../../PlasmaLean/Design/CircularModeSum.lean) give summable bounds. [Complex differentiation](../../PlasmaLean/Design/CircularModeSeries.lean) then verifies the equation. [Mean recovery](../../PlasmaLean/Design/CircularModeMean.lean) and [conjugate symmetry](../../PlasmaLean/Design/CircularModeReal.lean) show that the solution is centered and preserves reality.

The nonlinear step above uses this solver twice and verifies holomorphic dependence on the pressure.

## From approximate labels to an exact graph

[The selection theorem](../../PlasmaLean/Design/CircularNewtonSelection.lean) now starts with [a sequence of approximations](../../PlasmaLean/Design/CircularNewtonScheme.lean). For a measurable set of positive pressure drops of density one at zero it constructs a straightened $C^1$ Hamilton–Jacobi graph with exactly zero poloidal period at an irrational retained winding.

* [Quadratic decay](../../PlasmaLean/Design/CircularNewtonDecay.lean) makes the weighted corrections summable. [The period limit](../../PlasmaLean/Design/CircularNewtonDisc.lean) is holomorphic on the common pressure disc. [The labels](../../PlasmaLean/Design/CircularNewtonLimit.lean) converge pointwise with uniformly converging derivatives.
* The initial forward label is the first projection. The total derivative change is at most one half, so the denominator in the momentum ratio stays positive in the limit. Both [residuals vanish](../../PlasmaLean/Design/CircularNewtonResidual.lean). [Global label inversion](../../PlasmaLean/Design/CircularNewtonInverse.lean) and the [chain rule](../../PlasmaLean/Design/CircularNewtonGraph.lean) give the graphs used below.
* Independently, the [first variation](../../PlasmaLean/Design/CircularNewtonVariation.lean) and [mean cancellations](../../PlasmaLean/Design/CircularNewtonCenter.lean) check the proposed Newton step. They do not yet imply the required estimates.

The analytic construction still needs iterates on shrinking strips with the stated uniform correction and residual bounds, a common momentum domain and curvature bounds. Analyticity of the limiting real labels and vacuum continuation also remain open in Lean.

## Ordering periods by extrema

The [graph theorem](../../PlasmaLean/Design/CircularTiltSelection.lean) derives the slope estimates below. It assumes a bounded holomorphic period family on the retained set and real Hamilton–Jacobi graphs with inverse angular labels $A_i$, with $l\le (A_i)_x\le L$ and $m\le H_{pp}\le M$ between the momenta. All four bounds are positive.

Write $b,c,\delta$ for the differences of the two periods and of the windings, respectively. The [periodic test](../../PlasmaLean/Design/CircularTiltTest.lean) subtracts $bA_1+cu+s(A_2-A_1)$ from the potential difference. At an extremum the gradient vanishes. With $s=0$, testing both orders and adding gives [the quadratic bounds](../../PlasmaLean/Design/CircularTiltSquare.lean)
$$m l^2 b^2\le b\delta\le M L^2 b^2.$$

For $\delta>0$ and $b=0$ the one-sided bounds imply $c=0$. Set $s=\delta/(2ML^2)$. The momentum difference at an extremum is at most $sL$ in absolute value. Convexity then forces $\delta\le ML^2s$, a contradiction. Thus [the slope](../../PlasmaLean/Design/CircularTiltDistinct.lean) lies between $1/(ML^2)$ and $1/(ml^2)$. This argument works at rational and irrational windings alike.

The preceding convergence argument supplies these graphs under hypotheses on the approximations.

## Starting from the retained frequencies

[The holomorphic selection theorem](../../PlasmaLean/Design/CircularBridgeSelection.lean) starts on retained windings and returns zero real poloidal period there for a measurable density-one family of pressure drops. It assumes a common bounded holomorphic family, zero seed period and two-sided order estimates on retained windings.

* [Nearest retained endpoints](../../PlasmaLean/Design/CircularBridgeClosed.lean) define [linear interpolation](../../PlasmaLean/Design/CircularBridgeOrder.lean) on a smaller interval. It preserves both slope bounds.
* [Analytic factorization](../../PlasmaLean/Design/CircularBridgeSeed.lean) gives local vanishing or the seed power bounds. The [Cauchy estimate](../../PlasmaLean/Design/CircularBridgeCauchy.lean) supplies uniform control of the [interpolated derivatives](../../PlasmaLean/Design/CircularBridgeJet.lean).

## Returning to zero poloidal period

[The scalar pressure selection theorem](../../PlasmaLean/Design/CircularDropSelection.lean) constructs a measurable set of positive pressure drops of density one at zero. For every selected drop it finds a retained irrational winding at which the period vanishes. Any conclusion supplied at retained zeros for sufficiently small drops carries over to this set.

For a leading term of degree $k+1$, [the hypotheses](../../PlasmaLean/Design/CircularDropJet.lean) include two-sided slope bounds in frequency, the central size estimate, a lower derivative bound at the seed alone and a common bound on pressure derivatives of order $k+2$. The identically zero case is separate.

* [Finite differences](../../PlasmaLean/Design/CircularDropDifference.lean) control the first derivative by the values and a high derivative. Taking the step to be a large fixed multiple of the shell size [makes the variation small](../../PlasmaLean/Design/CircularDropTiny.lean) compared with the seed derivative.
* [Root displacement](../../PlasmaLean/Design/CircularDropRoot.lean) is at most a constant times $h^{k+1}$ on $(h/2,h]$. [The inverse bound](../../PlasmaLean/Design/CircularDropSlope.lean) grows at most as $h^{-k}$. Their product permits the [transfer of density](../../PlasmaLean/Design/CircularDropDensity.lean) from windings to pressures.
* [Dyadic summation](../../PlasmaLean/Design/CircularDropDyadic.lean) and [a measurable hull](../../PlasmaLean/Design/CircularDropMeasure.lean) suffice without any measurability assumption on the initial exceptional set.

The formal conclusion gives density one. The manuscript gives a quantitative power estimate. The theorem above supplies the interpolation step.

## Selecting the two windings

[The selection theorem](../../PlasmaLean/Design/CircularGapSelection.lean) starts with a winding of Diophantine exponent one and constant $2\gamma$. For every sufficiently small positive $u$ it chooses an exponent-three middle winding at distance between $u^2$ and $2u^2$ from the initial value, on the side away from zero.

* The three pressure identities give equal squared norms for the total and successive outer traces. In [the comparison theorem](../../PlasmaLean/Design/CircularGapRigidity.lean), opposite potential differences give opposite drift inequalities at equal winding. Vanishing drift forces the traces and periods to agree, even for a rational winding.
* [The graph argument](../../PlasmaLean/Design/CircularGapRoot.lean) extends a normalized scalar remainder and uses a contraction. The increasing root graph and its inverse both have Lipschitz constant at most two. Only roots in the original frequency set are used.
* [The local measure bound](../../PlasmaLean/Design/CircularGapDensity.lean) works for a gain of two in the exponent with halved constant. [Simultaneous selection](../../PlasmaLean/Design/CircularGapPeriod.lean) gives exponent-six pairs on both sides with exact cancellation and exponent-ten targets approaching the outer winding from either side.

The theorem assumes the analytic jump data, including an admissible outer centre, the period normalization of the total solution, common marked trace comparisons and the uniform remainder estimate. Constructing those data and producing the two separated physical interfaces remain open in Lean.

## Correcting two pressure jumps

[The two-interface theorem](../../PlasmaLean/Design/CircularStackPressure.lean) solves two residual equations under analytic assumptions. One extra scalar varies the middle longitude. For the prescribed pullback change, [period integration](../../PlasmaLean/Design/CircularStackPeriods.lean) proves that the poloidal period stays fixed and the longitude changes by $2\pi$ times the scalar.

* A symmetric Fredholm operator of index zero with a nondegenerate bilinear pairing [represents each cokernel functional](../../PlasmaLean/Design/CircularStackDual.lean) by an element of the shape kernel. Adding a scalar direction [preserves Fredholmness](../../PlasmaLean/Design/CircularStackFredholm.lean). External controls test the outer component.
* When that component vanishes, the second kernel equation and the Neumann condition give [zero vector trace](../../PlasmaLean/Design/CircularStackFace.lean) of the middle vacuum variation. The potential on the outer face is constant along an irrational flow. Tangency forces the whole vector to vanish.
* [One-sided uniqueness](../../PlasmaLean/Design/CircularStackContinuation.lean) requires vacuum only in the annulus, continuity on its closure and a $C^2$ extension across the outer face. A symmetric trace-free derivative killing the tangent plane [vanishes](../../PlasmaLean/Design/CircularStackRank.lean). Applying this to the Cartesian derivatives gives zero second derivative there. The [zero extension](../../PlasmaLean/Design/CircularStackPatch.lean) is therefore $C^2$ and vacuum. The [same rank argument at every order](../../PlasmaLean/Design/CircularStackFlat.lean) and analyticity of vacuum fields via TauCeti give uniqueness in the connected open region.
* The inner Neumann identity gives invariance of the weighted displacement. The [middle longitude pairing](../../PlasmaLean/Design/CircularStackMiddle.lean) removes that constant mode. [Reduction to external controls](../../PlasmaLean/Design/CircularStackPairing.lean) then permits the Cartesian winding construction.

The physical problem still requires a base equilibrium, the smooth shape residual, a symmetric index-zero Fredholm linearization and the trace, Neumann, pairing and layer identities. The theorem does not construct the initial pair of interfaces or prove stability.

## The Cartesian current and the field inside conductors

[The physical current](../../PlasmaLean/Design/CircularCartesianDomain.lean) is defined on the image of a meridional disk times one half-open turn and extended by zero elsewhere. [Change of variables](../../PlasmaLean/Design/CircularCartesianTransfer.lean) uses the local cylindrical radius as determinant, a volume-preserving split of the parameters, and Fubini. Applied to test gradients it proves weak conservation in physical space. Applied to the Biot–Savart kernel it gives [equality of the exterior field](../../PlasmaLean/Design/CircularCartesianField.lean) with the conductor-coordinate integral. This holds on an open neighbourhood of the observation set and preserves [all finite jets of the sum](../../PlasmaLean/Design/CircularCartesianTotal.lean).

If $|J|\le C$ everywhere, the [integral on a unit ball](../../PlasmaLean/Design/CircularCartesianSingular.lean) of the inverse square distance is $4\pi$. Outside that ball the kernel norm is bounded by the current magnitude. Hence the Cartesian Biot–Savart integral exists even inside a winding and the [global estimate](../../PlasmaLean/Design/CircularCartesianEstimate.lean) is
$$
 |B(x)| \le \frac{|\mu|}{4\pi}\left(4\pi C+\int_{\mathbb R^3}|J(y)|\,dy\right).
$$
[The combined pressure theorem](../../PlasmaLean/Design/CircularCartesianPressure.lean) uses this field. Bounds are finite for each chosen configuration and may depend on the wire radius and the retuned currents.

## Winding profiles for the pressure correction

[The pressure theorem for windings](../../PlasmaLean/Design/CircularBundlePressure.lean) realizes incident fields using the prescribed inverse-radius current density in conductor coordinates. For centre radius $A$ and disk radius $\rho<A$ put $R=A+p_0$ on the meridional disk and $M=\int_D R^{-1}\,dp$. The density $I/(MR)$ carries current $I$ through each cut.

* The map of the disk times a half-open turn into space is [injective](../../PlasmaLean/Design/CircularBundleInjective.lean). Its [volume factor](../../PlasmaLean/Design/CircularBundleJacobian.lean) is $R$. With that factor, [weak current conservation](../../PlasmaLean/Design/CircularBundleCurrent.lean) follows by integration around each closed circle. The same calculation of weights reduces the parametrized Biot–Savart integral to an inverse-radius mean of unit loop fields multiplied by $I$.
* [Taylor differentiation](../../PlasmaLean/Design/CircularBundleTaylor.lean) and [evaluation of the jet](../../PlasmaLean/Design/CircularBundleIntegral.lean) commute with the disk average away from the wires. [The unit response](../../PlasmaLean/Design/CircularBundleMount.lean) converges in every fixed uniform finite jet norm as $\rho$ decreases to zero.
* [Simultaneous correction](../../PlasmaLean/Design/CircularBundleSolution.lean) uses the neighbourhood of solvable data from the implicit function argument. For every sufficiently small common radius the centre lines remain fixed. The currents and shape may vary with the radius.

The theorem uses the volume integral in conductor coordinates. The result above supplies the Cartesian change of variables. The two-interface reduction above uses the same winding result under additional analytic hypotheses.

## Circular windings and current direction

The [selection theorem](../../PlasmaLean/Design/CircularWireSelection.lean) restricts all sources in the correction to circles. [Orthogonalizing the two axes](../../PlasmaLean/Design/CircularWireFrame.lean) changes the dipole jet by a scalar. Consequently the same arbitrary input frames are allowed. Translating the finitely many chosen circles to separate them preserves their shape.

For a loop on a sphere of centre $y$, [the radial component](../../PlasmaLean/Design/CircularWireRadial.lean) of the current at $x$ is zero. Indeed the squared distance from $x$ to the loop is an affine function of the scalar product of $x-y$ with the loop position relative to $y$. The radial integrand is the derivative of a periodic scalar primitive. For a circle the current also lies [in the plane of the loop](../../PlasmaLean/Design/CircularWirePlane.lean). A tube narrower than the radius misses the symmetry axis. These facts give the [azimuthal direction](../../PlasmaLean/Design/CircularWireAzimuth.lean) everywhere.

[The combined pressure theorem](../../PlasmaLean/Design/CircularWireRound.lean) retains the analytic assumptions below. The separate disk approximation above realizes the inverse-radius magnitude in the thermoelectric construction.

## Replacing the filaments by smooth currents

[The replacement theorem](../../PlasmaLean/Design/CircularWireRealization.lean) applies to any finite collection of admissible disjoint loops. All sufficiently small common radii give disjoint closed neighbourhoods avoiding the observation set. The currents can be smoothed inside them without changing the field anywhere outside them.

Write $s=|x-y|^2$. The [profile](../../PlasmaLean/Design/CircularWireProfile.lean) replaces $s^{-3/2}$ by a smooth $f(s)$ equal to it for $s\ge r^2$. The [curl calculation](../../PlasmaLean/Design/CircularWireKernel.lean) for a tangent $v$ gives
$$
\nabla_x\times[v\times f(s)(x-y)]
= (3f(s)+2sf'(s))v-D(f(|\cdot|^2)\,\mathrm{id})(x-y)v.
$$
The last term integrates to zero around the loop. The [density](../../PlasmaLean/Design/CircularWireVolume.lean) $(3f+2sf')/(4\pi)$ is nonnegative with integral one in three dimensions. [Maxwell's equations](../../PlasmaLean/Design/CircularWireMaxwell.lean) hold everywhere and [current is conserved](../../PlasmaLean/Design/CircularWireContinuity.lean).

[Exact equality of jets](../../PlasmaLean/Design/CircularWireExterior.lean) preserves the pressure residual for every sufficiently small radius, keeping the centre lines, current coefficients and corrected shape fixed. This [pressure application](../../PlasmaLean/Design/CircularWirePressure.lean) retains the analytic assumptions of the filament theorem. It supplies neither a current density bound nor the particular thermoelectric profile in the winding model.

## Computing the periods of the external coil

[The joint construction](../../PlasmaLean/Design/CircularMeridianNested.lean) places the filament $(1+\cos t,0,\sin t)$ outside the closed outer core. On both fixed tori it has zero poloidal circulation and any one prescribed common toroidal circulation after current scaling.

For a point of angle $\theta$ on the unit circle put $a=(1-\cos\theta)(1+\cos t)$. The squared distance to the filament is $1+2a$. The circulation integrand up to a positive constant is $(a-1)/(1+2a)^{3/2}$. Replacing the denominator by $3^{3/2}$ bounds it above on both sides of $a=1$. This is strict near $t=\pi$ and the comparison integral is zero. Thus the [unit period](../../PlasmaLean/Design/CircularMeridianAxis.lean) is strictly negative. [Straight-line homotopies](../../PlasmaLean/Design/CircularMeridianPeriods.lean) inside the unit tube give both periods on the surfaces.

[Subtraction of the matching current](../../PlasmaLean/Design/CircularMeridianDescent.lean) gives a single-valued potential when the field is vacuum on a whole round tube of radius at most one. More generally, `chart_subtract` applies to the image of a periodic $C^2$ map from the angular cover times an open disk. It assumes a global $C^2$ extension, the standard central circle, injective derivative on the parameter tube, and fibers given by angular translates. The image must lie in the vacuum region away from the filament. A [pullback primitive](../../PlasmaLean/Design/CircularMeridianPrimitive.lean) has constant change under a full turn. Its change vanishes on the axis, hence everywhere. The [inverse function theorem](../../PlasmaLean/Design/CircularMeridianLift.lean) then gives the derivative of the descended function. Constructing such a chart covering the compact region in the layer argument remains open in Lean.

The [pressure theorem](../../PlasmaLean/Design/CircularMeridianFilaments.lean) uses the physical coil pullback and an exact correction. The [normalization](../../PlasmaLean/Design/CircularMeridianPairing.lean) now follows from the computed periods. Invariance of the original tori after adding the auxiliary field does not follow.

## Realizing the incident field with Biot–Savart loops

[The filament theorem](../../PlasmaLean/Design/CircularCoilFilaments.lean) specializes the correction argument below to actual Biot–Savart fields. For any prescribed finite order $n$, the field space can be a closed subspace of [uniform jets](../../PlasmaLean/Design/CircularCoilJet.lean) through order $n$ on a compact observation set $K$, provided it contains the closed span of the loop jets.

* A [shrinking planar loop](../../PlasmaLean/Design/CircularCoilCircle.lean) with frame $u,v$, radius parameter $r$ and centre $y$ outside $K$ has unit-current field $rA(r,x)$. The [angular integral](../../PlasmaLean/Design/CircularCoilRing.lean) vanishes at zero radius. [Smooth division](../../PlasmaLean/Design/CircularCoilQuotient.lean) extends $A(r,x)/r$ through zero. Its value follows from the [angular moments](../../PlasmaLean/Design/CircularCoilMoment.lean) and the [dipole identity](../../PlasmaLean/Design/CircularCoilDipole.lean).
* [Uniform jet convergence](../../PlasmaLean/Design/CircularCoilShrink.lean) gives the limit of $r^{-2}B_r$ as $-(\mu_0/4)DP(x-y)(u\times v)$ with $P(z)=z/|z|^3$. Thus every such dipole belongs to the closed span used below.
* [Translations](../../PlasmaLean/Design/CircularCoilSource.lean) preserve admissibility locally. [Recovery of currents](../../PlasmaLean/Design/CircularCoilPhysicalSubspace.lean) identifies the resulting jet with that of a finite sum of filament fields. The curves have nonzero tangent everywhere, are simple modulo their period, avoid $K$ and are pairwise disjoint. [The sum is vacuum](../../PlasmaLean/Design/CircularCoilVacuum.lean) on the complement of their union.

The exact zero of the residual still requires its Fredholm and differentiability properties, a layer representation and the trace and pressure identities. The smooth replacement above supplies finite thickness. Bounds on the required currents remain open.

## Conditional finite-source correction

The [finite-source theorem](../../PlasmaLean/Design/CircularCoilPassage.lean) takes a Banach-space residual $F(x,H)$ with a zero at $(0,H_0)$, a continuously differentiable germ and a Fredholm shape derivative. For any neighbourhood of that pair it gives a finite family of disjoint translated source curves. Every sufficiently small perturbation of their fields admits signed currents and a shape giving an exact zero inside the neighbourhood. Pressure and prescribed circulation can be held fixed as parameters of the residual.

* [Duality](../../PlasmaLean/Design/CircularCoilDuality.lean) derives density modulo constants from the Neumann trace identity and energy signs. The [single-test proof](../../PlasmaLean/Design/CircularCoilWeak.lean) tests against the derivative of the weighted obstruction along the winding. This derivative has zero squared integral. [Irrationality and the meridian](../../PlasmaLean/Design/CircularCoilPeriod.lean) remove the remaining constant. [Detection](../../PlasmaLean/Design/CircularCoilDetection.lean) uses these two pairing identities.
* [Control selection](../../PlasmaLean/Design/CircularCoilSelection.lean) gives a basis in the quotient by the shape range. [Restriction](../../PlasmaLean/Design/CircularCoilFredholm.lean) removes the kernel. The [combined derivative](../../PlasmaLean/Design/CircularCoilBlock.lean) is bijective. [Implicit correction](../../PlasmaLean/Design/CircularCoilImplicit.lean) allows both the base field and the individual control fields to vary.
* [Layer approximation](../../PlasmaLean/Design/CircularCoilLayer.lean) puts an integral of dipoles in the closed span given individual approximations. [Finite approximation](../../PlasmaLean/Design/CircularCoilApproximation.lean) applies this span condition. [Translation](../../PlasmaLean/Design/CircularCoilTranslation.lean) avoids intersections because differences of two curves have three-dimensional measure zero. [Realization](../../PlasmaLean/Design/CircularCoilRealization.lean) preserves admissible clearance and exact solvability.

The theorem assumes the trace identity, the pressure pairings, the incident layer representation and approximation of each dipole. The [source model](../../PlasmaLean/Design/CircularCoilNearby.lean) specifies a curve and a continuous field response to translations. The filament specialization above supplies this response and the dipole approximation.

## Full Lorentz trajectories in the constructed vacuum regions

The [combined theorem](../../PlasmaLean/Design/CircularNestedExit.lean) selects a harmonic field and two nested irrational tori before choosing the species and horizon. The original two-species guiding-centre windows remain in the conclusion. Independently, for the core and open shell, the new [exit estimate](../../PlasmaLean/Design/CircularThermalExit.lean) bounds the number and initial energy fractions of uniform Maxwellian births that leave the region by time $H$ by $K(1+H)/L$. Touching the boundary counts. One sufficiently large multiplier works for any finite list of regions and populations, given a positive tolerance and horizons bounded by $T(L)$ with $T(L)/L\to0$.

* [Local flattening](../../PlasmaLean/Design/CircularFlatten.lean) identifies the whole nearby surface with a coordinate plane. [Both sides](../../PlasmaLean/Design/CircularBothSides.lean) uses connectedness to show that every torus point is approached from the core and from outside its closure. [Core charts](../../PlasmaLean/Design/CircularCoreCharts.lean) also use immersion to rule out zero speed of the field-line parametrization.
* [Oriented charts](../../PlasmaLean/Design/CircularOrientedChart.lean) give local equations with a [common positive direction](../../PlasmaLean/Design/CircularInward.lean) at a boundary point. This keeps the derivative nonzero when [gluing](../../PlasmaLean/Design/CircularGlueBoundary.lean). The [shell equation](../../PlasmaLean/Design/CircularShellFunction.lean) is the negative product of the two equations.
* [Core and shell](../../PlasmaLean/Design/CircularCoreCell.lean) supply the defining functions, and [Euclidean transfer](../../PlasmaLean/Design/CircularEuclidCell.lean) applies the regular-cell theorem. The result concerns the collisionless vacuum field. A finite-coil equilibrium with pressure and a derivation of collisional transport remain separate problems.

## From a regular boundary to a Maxwellian fraction

[Regular fraction](../../PlasmaLean/Design/CircularRegularFraction.lean) requires a continuous defining function with compact nonnegative set, $C^2$ and regular at its zeros. A $C^1$ field on a neighbourhood must be tangent and nonzero at those zeros. Births are in a nonempty open subset of the cell. These data suffice for the bound $K(1+H)/L$ at fixed inverse temperature.

A [local chart](../../PlasmaLean/Design/CircularLocalChart.lean) makes the defining function one coordinate. [Projecting to zero](../../PlasmaLean/Design/CircularStripPatch.lean) and using the Lipschitz inverse gives a nearby boundary point. [Slab volume](../../PlasmaLean/Design/CircularSlab.lean) bounds the inverse image of a thin box. A [finite cover](../../PlasmaLean/Design/CircularUniformStrip.lean) gives a common width and constants. [Regularity on the boundary](../../PlasmaLean/Design/CircularRegularStrip.lean) propagates to this collar. The proof rescales the defining function by a positive constant, preserving the contact event and giving the distance inequality used below.

## Constructing the global Lorentz flow

[Cell contact](../../PlasmaLean/Design/CircularCellContact.lean) takes a continuous defining function with compact nonnegative set and a $C^1$ field on a neighbourhood. A [cutoff](../../PlasmaLean/Design/CircularFieldExtension.lean) gives a bounded extension. [Global existence](../../PlasmaLean/Design/CircularGlobalODE.lean) and [joint continuity](../../PlasmaLean/Design/CircularAutonomousJoint.lean) give the trajectories. [Differentiation in initial data](../../PlasmaLean/Design/CircularFlowDerivative.lean) and [uniqueness on overlapping intervals](../../PlasmaLean/Design/CircularWholeVariation.lean) supply the variational equation for [ambient contact](../../PlasmaLean/Design/CircularAmbientContact.lean).

On the collar the gradient must be $C^1$, the field nonzero, and each point within distance $r$ of a boundary point. [Boundary tangency](../../PlasmaLean/Design/CircularLinearTangent.lean) and [compactness](../../PlasmaLean/Design/CircularCompactCollar.lean) now give the uniform bounds used below. The regular-boundary theorem above supplies the volume estimates.

## Full Lorentz contact for thermal populations

The [proof-status table](../../paper/README.md) distinguishes manuscript claims from the statements Lean actually checks. There is no integrated Lean existence theorem. The new formalization treats the collisionless estimate, before electric fields or diffusion are added.

* [Lorentz differentiation](../../PlasmaLean/Design/CircularLorentzDerivative.lean) proves speed conservation and cancels the leading perpendicular velocity in the corrected distance. [Traversal](../../PlasmaLean/Design/CircularTraversal.lean) takes the last passage at distance $5\eta$ before first contact. [Occupation](../../PlasmaLean/Design/CircularOccupation.lean) integrates the resulting residence time without a measurable choice of passage interval. [First contact](../../PlasmaLean/Design/CircularFirstContact.lean) combines these with a closed contact event and spatial estimates.
* [Liouville](../../PlasmaLean/Design/CircularLiouville.lean) proves a determinant derivative, divergence cancellation and preservation of phase volume with radial weights. [Phase contact](../../PlasmaLean/Design/CircularPhaseContact.lean) uses these for a six-dimensional sample. The assumptions include a differentiable, bijective time map and a variational equation.
* [Gaussian box estimates](../../PlasmaLean/Design/CircularGaussianBox.lean), [Gaussian moments](../../PlasmaLean/Design/CircularGaussianMoment.lean) and [the tail estimate](../../PlasmaLean/Design/CircularThermalTail.lean) allow unbounded speeds. [The combined theorem](../../PlasmaLean/Design/CircularMaxwellian.lean) bounds the integral over launches hitting the surface by time $H$ for density $\exp(-\beta |v|^2)$ or $|v|^2\exp(-\beta |v|^2)$. Its upper bound has the form $(c_0+c_1 H)/L$ with explicit convergent sums. For nonempty open launch regions the initial mass and energy are [finite](../../PlasmaLean/Design/CircularFiniteLaunch.lean) and [positive](../../PlasmaLean/Design/CircularPositiveLaunch.lean). The [fraction estimate](../../PlasmaLean/Design/CircularFraction.lean) gives a common bound $K(1+H)/L$ for both ratios at fixed $\beta>0$.

The nested vacuum construction above provides these functions. The six-dimensional invariance theorem does not by itself prove the singular fixed-speed sphere case.

## All-time linear ideal MHD evolution

The [linear dynamics proof](../../paper/linear-dynamics.tex) uses the two-gap estimate on all admissible field and surface variations. The vacuum response is the least norm variation with the prescribed closed-form pairings. The displacement operator is closable by distributional differentiation and the normal trace estimate. The [graph domain](../../paper/linear-domain.tex) permits tangential slip.

The skew-adjoint block operator gives a unique global weak evolution. The [traction calculation](../../paper/linear-traction.tex) identifies both total pressure conditions. [Lean](../../PlasmaLean/Design/CircularLinearEnergy.lean) checks the forced energy inequality, passage to endpoint limits and observable bounds given the form estimates. An initial velocity equal to the core field in the core and zero elsewhere gives unbounded tangential displacement.

## Combined thermal and alpha current

The [alpha dynamics](../../paper/alpha-voltage-law.tex) use the same voltages as the thermal particles. Linear drag reduces mechanical energy while angular scattering preserves it. With a compact speed distribution of mean kinetic energy 3.5 MeV, the uphill barrier at the adverse ends of the voltage rectangle eventually excludes all plateau births. The remaining layer births cannot change the required signs even at the fusion rate.

The [combined calculation](../../paper/alpha-current.tex) balances mean charge through both faces and includes drag heating and signed electrical work in the two heat equations. [Lean](../../PlasmaLean/Design/CircularAlphaCurrent.lean) checks selection under the face and power bounds with a handling allowance of up to 175 keV per fusion. The allowance does not establish the feasibility of fuel supply or ash exhaust.

## Two voltages and two thermal charge currents

The [voltage construction](../../paper/ambipolar.tex) uses smooth electric potential layers of base width $s^{-3/2}$. Half of the first jump lies on each side of the shared face. Moving against the voltage from either plateau to the sheet therefore costs at least half the barrier energy. On each side of the voltage rectangle the adverse contributions to the charge current are $o(1/s)$ per launch. A [short flight estimate](../../paper/downhill.tex) gives an opposing contribution of at least $c/s$ for one species under a specified mixture of short and long lifetimes.

The continuous outer charge current has a connected zero set component reaching the left and right sides. The inner charge current changes sign along it. [Lean](../../PlasmaLean/Design/CircularAmbipolar.lean) checks simultaneous selection and the joint power comparison given the signs, continuity and uniform heat estimates. The argument includes signed electrical work charged to the baths. This controls mean thermal tag currents across the two faces. Local neutrality, electric forces on the bulk and fast alpha currents are outside the result.

## All returns across the temperature jump

The [coupled process](../../paper/crossing-law.tex) changes collision coefficients and magnetic field at the shared pressure sheet. A phase density bound for fixed scale excludes grazing, giving finitely many crossings on each compact interval. To control energy without any uniform bound on their number, the [energy argument](../../paper/crossing-energy.tex) uses the common subprobability law of paths that have never touched a face. The energy drift and quadratic variation rate are uniformly bounded in velocity by $C(1+\log s)$ from the Coulomb kernel identity $K(z)z=0$.

The [maximal estimate and renewal calculation](../../paper/coupled-baths.tex) bound the expected largest absolute signed transfer up to base time $H$ by $C(1+H(1+\log s))^2/s$. With lifetimes $\log s$ and staggered replacement, the extra powers are $o(s^2)$ even with zero energy recovery. [Lean](../../PlasmaLean/Design/CircularRenewal.lean) checks the finite telescoping identity, the accounting and the power comparison from supplied aggregate bounds. Prescribed Maxwellian baths give the mechanical pressures. Weighted total variation controls integrated moment errors and leaves local neutrality and the electric field open.

## Thermal particles with collisions

In the [fixed Maxwellian bath](../../paper/landau-bath.tex) a tagged particle evolves under Lorentz transport and a velocity diffusion given by the linear test-particle Landau operator. Uniform position and Maxwellian velocity are invariant on a periodic extension. The [boundary test](../../paper/collision-contact.tex) divides the corrected distance by $\sqrt{1+|v|^2}$ before applying a smooth cutoff. Its generator is supported on a strip of volume at most $C\sqrt{1+|v|^2}/s$ at each velocity. The first-contact probability and the expected initial and contact energies of the particles hitting by base time $H$ are $O((1+H(1+\log s))/s)$.

Counting passages from fixed depth in a stationary path gives a rate $O((1+\log s)/s)$ per base time per particle. The power is subleading under dilation. [Lean checks](../../PlasmaLean/Design/CircularPassage.lean) the stationary rate implication given stopped sum estimates and the heat balance given the passage bounds. [Scattered alphas](../../paper/alpha-scatter.tex) still deposit at least 90 percent eventually under deterministic slowing. The stochastic estimates are on paper. The model leaves open the net flux of shallow returns across a coupled two-temperature interface.

## Thermoelectric coils and their supports

The [winding construction](../../paper/windings.tex) replaces each circular filament by a solid torus with azimuthal current density $c/R$ before solving the pressure equations. In each leg let $x$ be angular distance from the cold face and $h=\pm1$ the current direction in this coordinate. Opposite Seebeck coefficients $-ha$ support the same loop current. For resistivity $\rho$, conductivity $k$, $b=\rho c/a$, $d=\rho c^2/(2k)$ the temperature is $T_0+bx+dx(\pi-x)$ and the potential is $ahdx(\pi-x)$. Both junctions are equipotentials. The same heat enters at the hot contact as leaves at the cold one.

With $c=C/s$, the hot input is linear in $s$ plus a constant, while fusion power grows quadratically. [Lean](../../PlasmaLean/Design/CircularWinding.lean) checks the angular equations, junctions, temperature bound, scaling and the eventual factor of 23 over auxiliary plus hot input given the heat model estimates. The [clamped conductor argument](../../paper/winding-support.tex) gives vanishing stress under a specified elastic law. It uses a prescribed spatial domain, rigid supports and ideal thermal contacts. Neither support construction nor the full plant power budget is covered.

## Increasing the size at fixed temperature

The [dilation argument](../../paper/dilation.tex) changes length by $s^2$, field by $1/s$ and both pressures and densities by $1/s^2$. Each sheet current grows by $s$, preserving cancellation and its ratio to the field-producing circulation. The [thermal scaling identities](../../PlasmaLean/Design/CircularDilation.lean) give constant conduction powers and fusion and bremsstrahlung powers proportional to $s^2$. Under linear drag on the time scale $s^2$ the manuscript bounds first contact before a fixed fraction of alpha energy has been deposited.

In the [transfer model](../../paper/ray-balance.tex), frequencies up to $K/s$ contribute at most a constant times $K^3s$ to each net loss. Above the cutoff, all absorption in a cell is bounded by total high-frequency emission. Thus the signed loss in each cell divided by $s^2$ tends to zero. Lean checks the [cutoff implication and eventual steady budgets](../../PlasmaLean/Design/CircularScaledLosses.lean) given the input estimates. The core and edge receive positive auxiliary powers totalling less than one fifth of core bremsstrahlung. This leaves open the required size, engineering feasibility and accuracy of the transport laws.

## Cancelling the total current with two interfaces

The [two-step construction](../../paper/pressure-stack.tex) in the manuscript prescribes $p_1>p_2>0$ against vacuum. First match the entire jump at a single torus with zero poloidal circulation, and separately match its first part with a small nonzero poloidal circulation. Continue the intermediate field into a collar. For nearby invariant surfaces of winding $\nu$ in this collar, solve the remaining pressure equation with free exterior winding $\eta$. The exterior poloidal period has opposite slopes in the two winding parameters. A weighted Lipschitz estimate on the Diophantine sets bounds both slopes away from zero. Its interpolated zero curve therefore misses only a set of relative measure tending to zero on returning to actual permitted windings near the original pair. This produces arbitrarily close but distinct pressure interfaces.

The net toroidal current is exactly zero outside both sheets and arbitrarily small but nonzero between them. [The energy argument](../../paper/stack-energy.tex) keeps the first gap fixed while shrinking the second gap to a conducting wall. Compactness forces the displacement of the second interface to tend to zero for bounded magnetic cost. The first interface then sees the fixed-wall estimate. Independent tangent fields at both interfaces allow the finite-coil construction to persist. These results are on paper and supply no engineering clearance bound.

**A separate scalar test in Lean.** At the previous temperatures with pressure ratio $r=p_2/p_1$, the edge density and the prescribed decorrelation frequency both scale by $r$. They cancel in the inverse frequency part of the heat law. With positive core and edge volumes $V_c,V_e$ and total volume below one cubic metre, [inverse_floor and ratio_test](../../PlasmaLean/Design/CircularEdgeRatio.lean) give
$$
 L^2>\frac{100(V_c+V_e)^2}{1309 V_c V_e},\qquad
 f<0.108\frac{V_c V_e}{(V_c+V_e)^2}\le0.027
$$
under the model inputs of the [edge calculation](../../paper/edge-ratio.tex). Here $f$ is the net loss fraction of gross core cyclotron emission. This rules out fully escaping emission in that heat model even without the earlier edge volume restriction. The paper supplies the geometric and physical inputs separately. Using a bound on drift as a diffusivity input does not bound actual transport from below. The two-pressure thermal problem remains open.

## External coils and a scale obstruction

**On paper.** In the small-current family one can [replace the outer sheet by finite coils](../../paper/finite-coils.tex) by moving the pressure boundary a little. The pressure and net toroidal plasma current stay fixed. On the interface the independent tangent fields give the [shape derivative](../../paper/coil-shape.tex) principal symbol
$$
 -\frac{\zeta(Y_i)^2+\zeta(Y_o)^2}{\mu_0|\zeta|}.
$$
The derivative is elliptic and self-adjoint. The remaining finite-dimensional errors can be removed by [external loop currents](../../paper/coil-control.tex). Small circular loops test the potential variations. A meridian winding controls the last period. The implicit function theorem restores exact pressure matching. Radial smoothing gives disjoint current tubes without changing the field outside them. Interior tori and a nearby exterior conducting wall persist. The latter needs no equilibrium sheet current. This argument has no engineering bound on coil number, load, current density or clearance.

**A failed operating regime.** In the specific two-volume calculation, write $X$ for the minimum field on the plasma side of the outer face in tesla and $V$ for core volume in cubic metres. The assumed proton gyro-Bohm loss and thin shell give $P_w\ge9.6\times10^{10} V/X^2$ watts. The auxiliary cap leaves less than $1309 V$ watts for that loss and any extra radiation combined. Consequently $X>8000$ even with no added radiation. If the net additional loss is at least $f$ times the stipulated nonrelativistic optically thin core cyclotron power, the same budget forces $f<1.3\times10^{-9}$. Taking $f=1$ is impossible under these inputs. No such small escape fraction has been established.

[Lean checks the scalar inequalities](../../PlasmaLean/Design/CircularEdgeFloor.lean), including the conversion of proton and emission bounds and the contradiction. Geometry bounds, empirical scaling, emission law and applicability of these models at extreme fields are separate hypotheses. The obstruction concerns this operating model, not the equilibrium theorem. A useful next test is to change the edge pressure and thickness while keeping pressure balance, surface stability and the heat budget coupled.

## Thermal balance and first contact

The [collisionless Lorentz argument](../../paper/lorentz-retention.tex) bounds the fraction of spatially uniform isotropic births reaching the boundary by $C(s+Hs^2)/L$ at speed $s$ over time $H$. It applies to the core and to the shell separately. The key step integrates the speed of a corrected distance through a thin strip against the surviving distribution, whose density cannot increase by phase volume preservation. Maxwellian number and energy fractions are both $O((1+H)/L)$. Lean proves the Maxwellian estimate for regular cells. This first-contact model omits collisions and electric fields.

The [two-volume model](../../paper/thermal-balance.tex) fixes a core at 10 keV and a nonreacting edge at 0.1 keV. Densities in inverse cubic metres are $10^{20}$ and $10^{22}$, giving equal pressure. The core ion fractions are 16 percent deuterium, 16 percent tritium and 68 percent protium. The edge volume is positive and at most $10^{-5}$ of the core volume. The paper bounds normalized bounce drift on all simple wells by a constant times $E/L$ using the plasma trace. An assumed inverse-collision-frequency law and a gyro-Bohm law then give inverse-square losses for the fixed geometry. Applied to the small-current family, the temperature and force-balance pressures agree.

[Lean verifies](../../PlasmaLean/Design/CircularSteadyHeat.lean) the steady algebra for any positive coefficients of the two inverse-square losses, a supplied reactivity at 10 keV between 1.124 and 1.148 times $10^{-22}$ cubic metres per second, 90 percent alpha heat deposition and wall area at least four times the core volume in numerical SI units. For every sufficiently large field amplitude the two heat balances admit positive auxiliary inputs summing to less than one fifth of core bremsstrahlung. The four-times-mean peak assumption gives less than 100 kW per square metre and the stated cooling law gives less than 320 K.

The audit does not cover the analytic matching, wall stability, Lorentz or drift estimates, the inference of loss coefficients from geometry or the validity of the supplied laws. The model permits arbitrarily high fields, omits synchrotron losses, assumes sustained profiles and does not bound the required wall spacing from below. It is a conditional equilibrium and heat calculation. No conclusion about net electric power or accessible operation follows.

## Ideal MHD energy with a nearby wall

The [wall argument](../../paper/wall-stability.tex) and [energy calculation](../../paper/wall-energy.tex) are manuscript proofs outside the Lean audit. Keep the outer plasma surface and both interior magnetic tori. For pressure $p_i>0$ against vacuum and any imposed current limit $I_{\max}>0$, take every sufficiently large $L$ and put $t=\mu_0p_i/L^2$. Choose a Diophantine winding offset of magnitude between $t^{2/3}$ and $2t^{2/3}$ with the sign of the interior winding. The first correction of the analytic iteration gives a uniform change of direction at the interface and a nonzero net toroidal sheet current of order $t^{1/6}$ in physical units at fixed pressure. Thus the actual current falls below the prescribed tolerance. The exactly zero-current construction below is a different choice of exterior data.

Fix the fields before selecting a passive perfectly conducting wall on one of the arbitrarily close exterior tori. Freeze the plasma field into the material, take adiabatic exponent greater than one and minimize vacuum magnetic energy at fixed fluxes on both independent cuts. For a smooth displaced graph of height $f$ and slope at most one, with the wall and graph in the tube of radius $h$, write $E_B$ for the sum of squared magnetic field differences in the displaced domains, using the analytic extensions of the reference fields. Then
$$
\|f\|_2^2\le C h^{1/9} E_B,\qquad
\|f\|_{H^{1/2}}^2\le C E_B.
$$
The two independent fields control both tangential derivatives via normal fluxes. The vacuum thickness and the Diophantine bound control the low frequencies. The closed azimuthal form detects the constant mode. Conservation of flux paired against the two reference fields gives the potential energy difference as magnetic and compression costs plus a surface error of order $\|f\|_2^2$. Absorbing it proves nonnegative ideal second variation for all smooth displacements, with control of the normal displacement.

There is no uniform wall clearance in the zero-current limit. Neutral interior motions remain possible. No result on preservation of the graph class by evolution, resistive stability or kinetic stability is claimed.

## Analytic matching beyond the formalization

The [paper](../../paper/circular-stellarator.pdf) now gives an analytic argument for fixed interior data and a set of normalized pressure drops of density one at zero. The two new sections are **outside the Lean audit**. The formal statements below about the limitations of individual theorems still apply.

* [Seed upgrade](../../paper/analytic-seed.tex). In the analytic cubic chart the flux frame makes the normal mean error quadratic. The twist compensates the small divisor scale. The analytic graph has the same rotation as the constructed section, so strict twist identifies the two by angular ordering.
* [Pressure matching](../../paper/analytic-pressure.tex). Temporarily allow both increments of the potential to vary. Solving the energy equation for the azimuthal momentum yields a strictly convex reduced Hamiltonian. Straightening the flow simultaneously with solving the potential equation permits two successive cohomological inversions on a common Diophantine set. Convexity orders the resulting poloidal periods by winding.
* Interpolate only the scalar poloidal period across missing frequencies. Analyticity in the drop gives a finite order of vanishing at the seed winding unless its period is identically zero. In the finite-order case the inverse of the interpolated zero curve sends the excluded frequencies to a set of drops of density zero. Retaining actual frequencies gives analytic zero-current solutions. Their dense calibrated trajectories give maximality, uniqueness up to constants and full anchor coverage.
* The harmonic Cauchy problem gives a vacuum collar with matched normal stresses. The return inherits strict twist at the boundary and admits exterior magnetic tori. An externally supported continuous current sheet can terminate the field there. For this zero-current branch the remaining questions include stability of the plasma sheet, mechanical realization, discrete winding design and thermal performance open.

For formalization, the seed upgrade, nonlinear analytic iteration, order and density argument, harmonic continuation and weak force balance require separate checks. The exactly zero-current case lacks the transversality used in the wall estimate above.

## Distance from an anchor controls all limiting slopes

Fix either torus and a normalized pressure drop $t\ge0$. Use the semiconcavity constant $D$ of the next section and an upper metric bound $C$. Set $M=\max(3D,4C)$. At a critical anchor $q$ every dominated period lift $G$ with the prescribed period has the same differential $J_q$. The [two-sided comparison](../../PlasmaLean/Design/CircularAnchorQuadratic.lean) gives
$$
|G(q+v)-G(q)-J_q v|\le (D/2)\|v\|^2,\qquad \|v\|\le1.
$$
Indeed a viscosity envelope touches $G$ from above at $q$. The construction also applies to $-G$ with the opposite period. Each envelope has the same derivative at contact as the function it touches. This yields both estimates without assuming that $G$ solves either equation.

For a viscosity lift $F$, any limiting differential $P$ at $y$ satisfies $\|P-J_q\|\le M\|y-q\|$. For $\|y-q\|<r<1/2$ compare the upper support at $y$ with the lower bound from $q$ at $y+rv$ for unit $v$, using the upper bound from $q$ at $y$ as well. The three errors sum to at most $(D/2)(r^2+4r^2+r^2)$. Divide by $r$, test both signs, and let $r$ decrease to $\|y-q\|$. At larger distances [the global Lipschitz bound](../../PlasmaLean/Design/CircularContactBounds.lean) on the potential suffices. The comparison also works for two anchors of any dominated lift.

Consequently [a gap between limiting differentials](../../PlasmaLean/Design/CircularPressureDifferential.lean) $P,Q$ at $y$ excludes all anchors from the open ball of radius $\|P-Q\|/(2M)$ about $y$. If the same potential solves both viscosity equations, the two-sided estimate holds everywhere and its derivative is globally Lipschitz. The reverse equation at positive pressure remains to be proved.

## How much the poloidal derivative can jump

For either embedded irrational torus and each fixed normalized pressure drop $t\ge 0$, [pressure_quadratic](../../PlasmaLean/Design/CircularPressureQuadratic.lean) gives a common $B>0$ for all viscosity period lifts $F$ of that metric. In the product norm, for $\|v\|\le1$,
$$
S(q,v)=F(q+v)+F(q-v)-2F(q)\le B\|v\|^2.
$$
The metric $A$ is $C^2$ by the seed regularity and strict positivity. Take lower and upper ellipticity bounds $c,C$, with $C$ also bounding the Lipschitz constant of $A$, and take $H>0$ bounding its symmetric second difference divided by squared distance. Set $B=H+2C+4C^2/c+1$.

The key is to move the two comparison points closer together. For a short descent step of length $r$ from $q$ to $z$, compare $q\pm v$ with $z\pm(1-r)v$. [Pairing the two costs](../../PlasmaLean/Design/CircularCostPair.lean) cancels their linear errors. [The resulting estimate](../../PlasmaLean/Design/CircularContractStep.lean) is
$$
S(q,v)\le S(z,(1-r)v)+r(B-1)\|v\|^2+E r^2,
$$
with $E=8C+2(C+2C^2/c)$. At a [maximum](../../PlasmaLean/Design/CircularQuadraticUpper.lean) of $S-B\|v\|^2$ over the compact periodic cell and closed unit ball, this implies $0\le-r(1+B(1-r))\|v\|^2+Er^2$. Arbitrarily short steps force $v=0$.

[Dyadic subdivision](../../PlasmaLean/Design/CircularQuadraticSupport.lean) gives $F(q+v)-F(q)-P v\le B\|v\|^2/2$ for every reachable differential $P$. At fixed toroidal angle, going from $x$ to $y>x$, any reachable poloidal slope increases by at most $B(y-x)$. For each finite subset of $[a,a+2\pi)$ choose two reachable slopes at every point. [Their absolute gaps sum to at most $2\pi B$](../../PlasmaLean/Design/CircularLoopJumps.lean), since each downward gap must be recovered around the circle. Thus at most $2\pi B/\eta$ points can have gaps of size at least $\eta>0$. This leaves open whether corners occur.

## How pressure corners can run across the torus

Fix either torus and its signed winding $\iota$. For each $\varepsilon>0$, [corner_graphs](../../PlasmaLean/Design/CircularCornerGraphs.lean) gives a threshold such that at every smaller positive normalized pressure jump one can select the viscosity potential and field below with the following properties.

* All points where the potential fails to be differentiable lie in a countable union of graphs $x=\iota u+g(u)$ on the angular cover, each with $\operatorname{Lip}(g)\le\varepsilon$. Every section at fixed $u$ contains at most countably many such points.
* Suppose a curve has nonzero derivative $v=(v_x,v_u)$ at a parameter and $|v_x-\iota v_u|\ge\varepsilon|v_u|$. At this point differentiability of the restricted potential is equivalent to full differentiability. In particular testing the one-dimensional poloidal restriction suffices.

### Proof

A [unique limiting differential](../../PlasmaLean/Design/CircularUniqueDifferential.lean) forces differentiability. Indeed, nearby ordinary derivatives must approach this limit by compactness. The upper tangent estimate at the point controls the increment from above. Applying the same estimate back towards the point from nearby differentiability points and passing to the limit gives the other inequality.

At a corner take distinct limiting differentials $P,Q$, with tangent vectors $X,Y$. The norm law gives $(X-Y)\cdot(X+Y)=0$. Thus $P-Q$ vanishes on the vector $v$ defined by $dK(v)=w(X+Y)/2$, where $dK(\iota,1)=wB$. Uniform closeness to the seed and uniform injectivity estimates for $dK$ place $v$ strictly inside the cone $|v_x-\iota v_u|<\varepsilon |v_u|$. The kernel is a line, so the differentials [disagree in every transverse direction](../../PlasmaLean/Design/CircularSeparateDuals.lean). Along a differentiable restriction, all upper tests give the same tangential derivative. This rules out a hidden transverse corner.

On the compact transverse unit directions $|P-Q|$ has a positive minimum. Subtracting a linear function sufficiently close to $(P+Q)/2$ therefore gives a [strict local maximum along all transverse chords](../../PlasmaLean/Design/CircularTransverseChord.lean). Choose the linear function from a countable dense set and the neighbourhood from a countable base. Two corners sharing the same choices cannot be joined by a transverse chord, since each would have to give a strictly larger value than the other. Thus $x-\iota u$ is a single-valued $\varepsilon$-Lipschitz function of $u$ on each class. [Lipschitz extension](../../PlasmaLean/Design/CircularGraphCover.lean) gives the claimed graphs on the real line.

The graphs cover the singular set. The construction does not show that a graph is itself singular, or that any corner exists. Ruling out corners would prove continuous differentiability by the regularity theorem below.

## One surface field for every path

Take either torus $K$ and include the positive amplitude in the confined field $B$. For every positive pressure drop $p_i-p_o$ and $\mu>0$, [path_pressure](../../PlasmaLean/Design/CircularPathPressure.lean) gives a maximal-period viscosity potential $F$ and a single tangent representative $O$ such that
$$p_i+\frac{\|B(q)\|^2}{2\mu}=p_o+\frac{\|O(K(q))\|^2}{2\mu}$$
at **every** angular point. For every Lipschitz path $\gamma:\mathbb R\to\mathbb R^2$ and every interval $[a,b]$ the following integral exists and satisfies
$$\int_a^b\langle O(K(\gamma(s))),(K\circ\gamma)'(s)\rangle\,ds
=F(\gamma(b))-F(\gamma(a)).$$
In particular the actual loop current integral vanishes on **every** poloidal section. The same choice of field works for all paths, even those lying in a set of angular area zero.

### Choosing values at corners

At each point choose a [limiting differential](../../PlasmaLean/Design/CircularReachable.lean) along a sequence of differentiability points approaching it. Such limits exist by compactness of the bounded differentials in finite dimension. The sets of choices agree under angular period shifts, allowing a periodic selection. The [surface gradient](../../PlasmaLean/Design/CircularSelectedGradient.lean) associated with that differential is tangent and inherits the exact norm law by passage to the limit.

The uniform upper tangent bound yields a differentiable upper test at the point with the chosen differential. Wherever both $\gamma$ and $F\circ\gamma$ are differentiable, the test composed with $\gamma$ touches the restriction from above, so their derivatives agree. This [one-dimensional argument](../../PlasmaLean/Design/CircularPathPrimitive.lean) applies almost everywhere along each path separately. Absolute continuity then recovers the endpoint formula. It avoids assuming that an angular null set cuts every path in a null set.

The [representative](../../PlasmaLean/Design/CircularSelectedTrace.lean) is continuous at each differentiability point as a function on the full angular cover. At unit amplitude the selected fields approach the seed uniformly everywhere as the jump tends to zero. Choices at a corner may differ. The result leaves continuity there, extension to a vacuum volume and equilibrium stability open.

## How far do the critical anchors extend?

The common first-order data below extend over a set which [meets every toroidal section](../../PlasmaLean/Design/CircularPhaseRamp.lean). In fact every Lipschitz phase with increments $(0,2\pi)$ takes every real value on the lifted anchor set. For the irrational bounding tori at unit amplitude, [a second theorem](../../PlasmaLean/Design/CircularAnchorDensity.lean) says that for each $\varepsilon>0$ there is a single threshold such that for every smaller positive pressure jump and every point on the angular cover, an anchor lies within $\varepsilon$. This permits holes at a fixed positive jump.

### A test using the period

Suppose a Lipschitz trial potential with larger toroidal period is locally dominated except on a closed periodic set $E$. [The set must contain an anchor](../../PlasmaLean/Design/CircularAnchorTrial.lean). Otherwise finitely many maximal lifts have strict local margins covering $E$ modulo the periods. Add a small positive multiple of the trial to their sum, then normalize by the total weight. Wherever domination of the trial could fail, one margin absorbs the excess. Subdivision gives global domination, contradicting maximality.

If a phase misses a value on all anchors, compactness modulo periods gives a gap. Integrating a nonnegative periodic function supported in that gap and composing with the phase yields a trial with arbitrarily large period that is locally constant near every anchor.

### Forcing an anchor into a patch

Choose a nonnegative periodic $C^5$ function $g$ positive somewhere and supported in the patch modulo periods. The trace solver gives a closed field $X$ with $\langle X,B\rangle=g$. Its toroidal period $\ell$ is [strictly positive](../../PlasmaLean/Design/CircularPositiveSource.lean). A nonpositive period and the nonnegative derivative along the irrational seed flow would force a local minimum even at a point with positive derivative.

The field for the constant source one gives a period upper bound $4\pi+ta$. Choose $k>0$ with $k\ell=a+1$. Then the [trial field](../../PlasmaLean/Design/CircularAnchorSource.lean) $B+tkX$ has larger period and its squared norm increases by $2tk g+t^2k^2\|X\|^2$. Outside $\{2kg\ge1\}$ this is at most $2t$ for sufficiently small $t$. The period test puts an anchor inside that set. A finite cover by smaller patches makes the threshold independent of the angular point.

## Where is the pressure field classical?

For either bounding torus at unit amplitude and $0\le t\le1$, [the regularity theorem](../../PlasmaLean/Design/CircularPressureRegularity.lean) gives a maximal-period viscosity potential $F$ and a nonempty closed set $S$ of critical anchors on the angular cover. At each such point no dominated lift at the same period can have a strict local margin in the cost bound.

* **Agreement on $S$.** Every dominated lift with these periods is differentiable at every anchor. All give the same surface gradient there. This common field is continuous on $S$ and obeys the exact pressure law.
* **Continuity on the differentiability set.** For the selected viscosity potential the surface gradient is continuous relative to the full set of differentiability points. This statement does not assign a derivative at a corner.
* **Criterion for $C^1$.** The selected potential is continuously differentiable exactly when $-F$ also solves the viscosity equation for the same metric. Equivalently, a differentiable lower test exists at every point. The reverse condition concerns the negative of this very solution. Finding an unrelated viscosity solution with opposite periods would leave the question open.

### How the proof detects a corner

Let $r$ be a sufficiently small radius and $\|v\|\le r$. A [descent step](../../PlasmaLean/Design/CircularSymmetricStep.lean) of length $r$ gives a common comparison point for $q+v$ and $q-v$. Adding their upper bounds cancels the linear term in the frozen Euclidean norm. For a constant $D$ independent of $q$ one obtains

$$F(q+v)+F(q-v)-2F(q)\ \le\ D r^2+D\|v\|^2/r.$$

Taking $r$ to be a large fixed multiple of $\|v\|$ and then shrinking $\|v\|$ makes the right side arbitrarily small relative to $\|v\|$. At a [lower contact](../../PlasmaLean/Design/CircularSecondBound.lean) the test controls both increments from below, so the derivative exists and equals the test derivative.

To make the upper tangent estimate uniform over differentiability points, [halve the displacement](../../PlasmaLean/Design/CircularUpperTangent.lean) and multiply the comparison radius by $2/3$ at each step. After rescaling, the two errors decay by factors $8/9$ and $3/4$. Comparing these upper estimates at nearby points with the derivative at the reference point proves [relative continuity](../../PlasmaLean/Design/CircularContact.lean). Taking limits of bounded derivatives along differentiability points approaching an arbitrary point gives an [upper test](../../PlasmaLean/Design/CircularUpperContact.lean) there. Applied to $-F$ this supplies the missing lower test for $F$, proving [sufficiency of reversibility](../../PlasmaLean/Design/CircularReversible.lean). Necessity follows by differentiating at contact.

### Why all lifts agree at anchors

Reversing increments preserves the anchor condition because continuity of the metric absorbs the cost of exchanging the two endpoints of a short segment. At an anchor, [envelopes for both signs](../../PlasmaLean/Design/CircularAnchorContact.lean) touch any given lift from opposite sides. The lower test and the upper envelope squeeze it to first order. To compare two lifts, shift their values to agree at the anchor and take their maximum. It is another admissible lift, hence differentiable there. Both original derivatives must equal its derivative by [local minimality of the differences](../../PlasmaLean/Design/CircularAnchorDerivative.lean).

The theorem leaves open whether the anchors fill the torus or a reversible solution exists. Even a positive answer would still require an exterior extension argument.

## A global angular coordinate from the pressure potential

On either bounding torus at unit amplitude, write $V=(\iota,1)$ for the straight seed direction. For all sufficiently small positive jumps there is a viscosity potential $F$ at maximal toroidal period $m$ with the following [coordinate theorem](../../PlasmaLean/Design/CircularPressureChart.lean).

* There is a constant $d>0$ independent of the jump such that $F(q+sV)-F(q)\ge ds$ for **every** $q$ and $s\ge0$.
* There is a bi-Lipschitz homeomorphism $H$ of the angular plane with $F(q)=m H(q)_2/(2\pi)$. The displacement $H(q)-q$ is parallel to $V$. The map commutes with each angular period translation, so the coordinate change descends to the torus.

To see why corners pose no problem for the first assertion, take uniform lower bounds $b>0$ on the seed strength and $a>0$ on the clock $w$ in $dK(V)=wB$. At differentiability points, the exact norm law and the vector estimate with tolerance $b$ give $\langle\nabla_K F,B\rangle\ge b^2/2$. Thus $d=ab^2/2$ works for the directional derivative. A plane null set could contain a whole line. [Translation invariance and Fubini](../../PlasmaLean/Design/CircularRise.lean) give the derivative bound almost everywhere along almost every translated line. Absolute continuity gives the increment bound there, and closedness extends it to every base point.

For the second assertion match $F$ to the linear potential $G(q)=m q_2/(2\pi)$ along each line. Both functions increase at a uniform positive rate and reach every real level. [The crossing time](../../PlasmaLean/Design/CircularLevelTime.lean) varies Lipschitz continuously with the starting point by the lower slope bound. [Exchanging the potentials](../../PlasmaLean/Design/CircularLevelChart.lean) constructs the inverse. Uniqueness along each line gives equivariance under common period shifts.

This straightens potential levels. It does not straighten exterior magnetic trajectories or prove continuity of the surface gradient. A small corner is compatible with a bi-Lipschitz change of coordinates.

## Viscosity pressure matching and uniform control

Fix an irrational bounding torus $K$. Write $B$ for the interior field on it, and $t=\mu(p_i-p_o)>0$. The angular cost of a velocity $v$ at $q$ is
$\|A(q)v\|=\sqrt{\|B(q)\|^2+2t}\,\|dK_q v\|$.
For [any positive interior amplitude](../../PlasmaLean/Design/CircularViscosityPressure.lean) there is a Lipschitz potential with zero poloidal increment and maximal toroidal increment. At **every** point, a differentiable upper test has squared surface gradient at most $\|B(q)\|^2+2t$. A differentiable lower test attains equality. Taking the potential itself as test gives equality wherever it is differentiable, hence almost everywhere. The poloidal current vanishes on almost every section.

### Selecting the potential

A dominated potential cannot gain more along any segment than the integral of its cost. At the maximal toroidal period there is a [point common to all maximizing potentials](../../PlasmaLean/Design/CircularCriticalAnchor.lean) where none admits strict local domination with a positive margin. Otherwise finitely many neighborhoods cover a period cell. Averaging the associated potentials gives enough slack on each neighborhood to increase the toroidal period by adding a small linear term. Subdivision recovers domination on arbitrary segments, a contradiction.

Take the [maximal envelope](../../PlasmaLean/Design/CircularCriticalViscosity.lean) with prescribed values at translates of this point. Domination controls upper tests. If a lower test were too flat away from these translates, a local modification would raise the envelope. At the translates a periodic modification would give strict local domination, contradicting the choice of point. This selection is important because almost-everywhere equality alone need not give the lower test inequality.

### From angular increments to vector control

At unit amplitude, for every $\varepsilon>0$, [one threshold](../../PlasmaLean/Design/CircularUniformPressure.lean) works for all sufficiently small positive $t$ and all differentiability points of the selected potential $F_t$. There
$\|\nabla_K F_t-B\|<\varepsilon$ and $\langle\nabla_K F_t,B\rangle>0$.
The argument has three steps.

1. [Irrational winding](../../PlasmaLean/Design/CircularIncrementControl.lean) gives a uniform finite travel time to approximate any nearby endpoint modulo periods. The excess cost along the seed flow tends to zero for that fixed time. The sign of the toroidal wrap and the maximal period give a one-sided increment bound relative to the seed potential.
2. [Cone comparison](../../PlasmaLean/Design/CircularIncomingDirection.lean) supplies descending steps using the lower test condition. Starting at a differentiability point and doubling the scale preserves a quadratic cost deficit for the metric frozen at the starting point. The changes of direction are bounded by a constant times the square root of the scale, so their sum is controlled by the largest scale.
3. [Direction stability](../../PlasmaLean/Design/CircularDirectionStability.lean) compares the resulting displacement with the Taylor expansion of the seed at a fixed small scale. Choose the pressure jump only after fixing that scale. [Uniform convergence of directions](../../PlasmaLean/Design/CircularUniformDirection.lean) and the exact norm law give the vector estimate.

The estimate does not exclude a corner of small angle at a fixed positive jump. A classical trace, exterior vacuum extension and stability remain open. The mean-square result below applies to a wider class of selections and controls the first-order term.

## First variation of the exterior field in mean square

Fix either bounding torus and take the interior field $B$ at unit amplitude. Let $t>0$ be half the prescribed change in squared field strength. For every $t$ the [existence theorem](../../PlasmaLean/Design/CircularStrongResponse.lean) supplies an exterior trace $O_t$ at the maximal toroidal period, with exact pressure matching almost everywhere. The [angular response theorem](../../PlasmaLean/Design/CircularAngularResponse.lean) gives a single $C^{13}$ closed tangent field $X$ with $B\cdot X=1$ such that **every selection** of these traces satisfies

$$
\lim_{t\downarrow 0}\int_Q
\left\|\frac{O_t-B}{t}-X\right\|^2\,dq=0,
\qquad Q=(-\pi,\pi]^2 .
$$

No continuity of the selection in $t$ is assumed. For each fixed $\varepsilon>0$ one also has

$$
\left|\left\{q\in Q:
\left\|\widehat{O_t}(q)-\widehat B(q)\right\|\geq\varepsilon
\right\}\right|=o(t^2).
$$

Here hats denote normalization to unit length, with the zero vector sent to zero. The measure is angular Lebesgue area. These estimates constrain the vector direction as well as the magnitude. They allow large deviations on small sets and give no uniform derivative bound for $O_t$.

### Weighted energy and the transverse term

Write $D=(\iota,1)$ and $dK(D)=wB$. The [clock](../../PlasmaLean/Design/CircularTraceLift.lean) $w$ is bounded below by a positive constant. If the potential of a trace $O$ has poloidal and toroidal increments $(0,m)$, [integration on the angular cell](../../PlasmaLean/Design/CircularCellIntegral.lean) gives $\int_Q w O\cdot B=2\pi m$. With $m_*(t)$ the maximal period and $4\pi+at+bt^2+ct^3+dt^4$ its quartic approximation, [the energy identity](../../PlasmaLean/Design/CircularTraceEnergy.lean) is

$$
E(t)=\int_Q w\|O_t-B\|^2=4\pi(4\pi+at-m_*(t)),\qquad
\int_Q w\|X\|^2=-4\pi b .
$$

The first two signed equations give $\int_Q w=2\pi a$ and the second identity. The fifth-order period estimate thus determines the limit of $E(t)/t^2$. To obtain convergence to the vector $X$ we also need the mixed term.

Write $X=dK(V)$ using [tangent coordinates](../../PlasmaLean/Design/CircularTangentCoordinates.lean). Solve $dH(D)=w(V_1-\iota V_2)$ with zero poloidal increment. Put $\beta=w V_2+\partial_1 H$. For a trace $O$ with Lipschitz potential $F$, [the transverse test](../../PlasmaLean/Design/CircularTransverseTest.lean) gives

$$
\int_Q w (X-\beta B)\cdot O =
\int_Q (\partial_2 H\,\partial_1 F-\partial_1 H\,\partial_2 F)=0.
$$

The [integration by parts](../../PlasmaLean/Design/CircularCellWedge.lean) uses symmetry of the second derivatives of $H$ and the zero poloidal increments. Testing $O_t$, $B$ and $X$ and using pressure balance gives, for $M\geq\sup|\beta|$,

$$
0\leq\int_Q w\|O_t-B-tX\|^2
\leq (1+tM)E(t)-t^2\int_Q w\|X\|^2 .
$$

After division by $t^2$ the [upper bound](../../PlasmaLean/Design/CircularResponseBound.lean) tends to zero. Removing the clock weight and applying the measure bound to the remainder gives the two conclusions above. The regularity and volume-extension questions remain open.

## Earlier almost-everywhere balance using the totalized derivative

Fix either of the two bounding tori in [confined_construction](../../PlasmaLean/Design/CircularConfinedConstruction.lean), with parametrization $K$. Write $B$ for the confined vacuum field on this torus **including** its amplitude $L>0$. For every $\mu>0$ and $p_i>p_o$, [pressure_ae](../../PlasmaLean/Design/CircularPressureAE.lean) constructs a Lipschitz potential $F$ on the angular cover. Its surface gradient $O$ is tangent and periodic, and

$$
p_i+\frac{\|B\|^2}{2\mu}=p_o+\frac{\|O\|^2}{2\mu}
$$

holds almost everywhere in the two angular coordinates with respect to product Lebesgue measure. The potential has zero poloidal increment and a positive toroidal increment strictly larger than $4\pi L$. Its [restricted derivatives](../../PlasmaLean/Design/CircularEikonalLoops.lean) integrate to the prescribed increments on every coordinate loop. For the ambient representative of the surface gradient the contract's poloidal integrand is integrable on every section and the loop current vanishes for almost every toroidal angle. This earlier representative uses the totalized derivative, which vanishes at points of nondifferentiability. The limiting-gradient selection above removes the exceptional sections.

The ambient representative specifies surface values only. The result gives neither a continuous exterior field nor a weak equilibrium on a volume. The existing transform and particle theorems apply to the original interior field. The two interfaces are treated individually.

### Selecting a period and enforcing equality

Set $t=\mu(p_i-p_o)$ and $A(q)=\sqrt{\|B(q)\|^2+2t}\,dK_q$. A potential is [dominated](../../PlasmaLean/Design/CircularDomination.lean) if $F(y)-F(x)\leq M$ whenever $\|A(z)(y-x)\|\leq M$ throughout the straight segment from $x$ to $y$. We require zero poloidal increment.

1. The [original field potential](../../PlasmaLean/Design/CircularPressureMetric.lean) is dominated. The periodic metric gives a common Lipschitz bound. The [largest allowed toroidal increment](../../PlasmaLean/Design/CircularCriticalPeriod.lean) is attained by taking potentials approaching the supremum, subtracting their values at zero and taking a common ultrafilter limit pointwise. The inequalities and increments pass to the limit.
2. For any allowed increment, fix the potential values on the lattice $(2\pi\mathbb Z)^2$. Take the [greatest dominated function](../../PlasmaLean/Design/CircularDominatedEnvelope.lean) bounded above by those values on the lattice. Translation symmetry gives the required increments.
3. Away from the lattice, at a differentiability point, strict slack in every nonzero direction would give a uniform margin on the unit sphere. A [local cone](../../PlasmaLean/Design/CircularStrictTent.lean) then raises the value at that point while staying below the old function on the boundary of a small ball. Taking the larger function inside [preserves domination](../../PlasmaLean/Design/CircularDominatedBump.lean), contradicting maximality. Rademacher's theorem gives [saturation almost everywhere](../../PlasmaLean/Design/CircularPeriodicEikonal.lean). The [surface-gradient argument](../../PlasmaLean/Design/CircularEikonalGradient.lean) turns this directional saturation into the exact squared-norm identity.

### A regularity obstruction and a quantitative prediction

The [comparison theorem](../../PlasmaLean/Design/CircularCriticalTrace.lean) forces every classical exact trace in the positive-period, zero-poloidal-increment class to use the maximal increment. The proof compares a dominated potential with a scaled classical one at a minimum of their periodic difference. This also shows why almost-everywhere matching alone cannot certify a classical trace. At the original increment $4\pi L$ the same construction gives an almost-everywhere solution, yet [no such potential can be twice continuously differentiable](../../PlasmaLean/Design/CircularCriticalExpansion.lean) for a positive jump.

For unit amplitude and sufficiently small positive $t$, write $m_*(t)$ for the attained maximal increment and $m(t)$ for the quartic below. The [enclosure](../../PlasmaLean/Design/CircularCriticalExpansion.lean)

$$
\left|m_*(t)/m(t)-1\right|\leq C t^5
$$

holds without assuming a classical solution exists. Scaling the quartic field slightly down gives an allowed period. Scaling it up gives a comparison bound on every allowed period. The open regularity problem concerns the maximal period. Even a smooth trace would still require an exterior extension.

## A fixed interior field and a fourth-degree exterior correction

On either selected torus write $B$ for the unit-amplitude seed, $L>0$ for the amplitude and $t=\mu(p_i-p_o)/L^2$ for the normalized pressure jump. The [exterior pressure theorem](../../PlasmaLean/Design/CircularExteriorPressure.lean) keeps the confined field $LB$ unchanged. For any fixed pressures and positive permeability, at all sufficiently large amplitudes there is a nonvanishing exterior trace $O$ satisfying

$$
\left| p_o+\frac{\|O\|^2}{2\mu} -
\left(p_i+\frac{\|LB\|^2}{2\mu}\right)\right|
\leq \frac{C|\mu(p_i-p_o)|^5}{2\mu L^8}.
$$

The constant depends on the torus and the field. It is independent of pressure and amplitude. The outer data have zero poloidal loop current, positive toroidal period and compatible first derivatives for the vacuum equations. The estimate is uniform over the interface. It does not establish an exterior solution on a volume or exact pressure balance at finite amplitude.

### The four equations

The [signed return solver](../../PlasmaLean/Design/CircularSolveTrace.lean) prescribes $B\cdot X=g$ for a doubly periodic scalar $g$. It returns a periodic tangent field whose dual is a differential on the angular cover, with zero poloidal increment. Solving the return equation costs three derivatives and taking the surface gradient costs one. The [successive right sides](../../PlasmaLean/Design/CircularPressureCoefficients.lean) give the following regularity.

| Field | Inner product with $B$ | Proved order |
| --- | --- | --- |
| $X$ | $1$ | 13 |
| $Y$ | $-\|X\|^2/2$ | 9 |
| $Z$ | $-X\cdot Y$ | 5 |
| $W$ | $-X\cdot Z-\|Y\|^2/2$ | 1 |

Set $U(t)=B+tX+t^2Y+t^3Z+t^4W$ and $O=L U(t)$. The [expansion](../../PlasmaLean/Design/CircularPressureExpansion.lean) cancels all terms through degree four in $\|U(t)\|^2-\|B\|^2-2t$. For $|t|\leq1$ the absolute remainder is bounded by $10M|t|^5$ whenever $M$ bounds the four squared coefficient norms. The current estimates exhaust the available regularity at this stage. Repeating this iteration indefinitely would require new estimates.

### A necessary toroidal period for exact matching

The [contact lemma](../../PlasmaLean/Design/CircularTraceContact.lean) compares two closed tangent fields with vanishing poloidal increment and toroidal increments $m,l$ with $l\ne0$. Subtract $m/l$ times the second potential from the first. The difference is periodic, so it has a critical point. Tangency implies that the first field equals $m/l$ times the second there.

For an exact normalized trace the squared norm is $\|B\|^2+2t$. The [period laws](../../PlasmaLean/Design/CircularPressureLaw.lean) give uniqueness of the positive period for a given jump when the compared trace is nowhere zero. Periods increase strictly with the jump. For distinct jumps and a strict convex combination, if all three exact traces exist then the intermediate period strictly exceeds the same combination of endpoint periods. This follows by applying contact to the weighted sum of the endpoint fields, whose squared norm is strictly smaller everywhere than the intermediate target.

The [quartic prediction](../../PlasmaLean/Design/CircularQuarticPressure.lean) has period $m(t)=4\pi+at+bt^2+ct^3+dt^4$ with $a>0$ and $b<0$. For all sufficiently small $t\geq0$, **every** exact trace in this class with positive period $l$ obeys

$$
\left|\frac{m(t)}{l}-1\right|\leq C' |t|^5.
$$

This is a conditional restriction on exact solutions. It leaves existence open. The next analytical issue is control of the changing characteristic direction in the linearization at the corrected trace.

## Exact pressure balance when both interface fields can vary

On either of the two tori in [confined_construction](../../PlasmaLean/Design/CircularConfinedConstruction.lean), write $B$ for the unit-amplitude vacuum field and $X$ for the surface gradient from the next section. Fix any $\mu>0$ and pressures $p_i,p_o$. For all sufficiently large $L$ the [two-sided construction](../../PlasmaLean/Design/CircularBalancedTraces.lean) gives two nowhere-zero tangent fields

$$
c=\frac{\mu(p_i-p_o)}{2L},\quad I=LB-cX,\quad O=LB+cX .
$$

Since $B\cdot X=1$, the two terms $c^2\|X\|^2$ cancel in the difference of squared norms. Thus

$$
p_i+\frac{\|I\|^2}{2\mu}=p_o+\frac{\|O\|^2}{2\mu}.
$$

Each [trace](../../PlasmaLean/Design/CircularTraceFamily.lean) is $C^1$. Its dual has a $C^2$ potential on the angular cover with positive toroidal increment $4\pi L\mp cm$ and zero poloidal increment. Lean checks [zero loop current](../../PlasmaLean/Design/CircularTraceCurrent.lean) using the contract integral. The ambient representative in that calculation specifies values on the surface only.

There is also a pointwise check on the first normal derivative. For a parametrization $K$ and either trace $Y$, differentiating $Y\cdot dK=dG$ gives [symmetry](../../PlasmaLean/Design/CircularTraceSymmetry.lean) of the tangential block. The [completion lemma](../../PlasmaLean/Design/CircularVacuumJet.lean) constructs at each point a linear map $A$ with $A\,dK=dY$, zero curl and zero divergence. It first symmetrizes an extension of the tangent derivative, then subtracts a multiple of the normal projection to remove its trace. No neighborhood field is supplied by this argument.

### Why the mean constraint matters

The [selection proof](../../PlasmaLean/Design/CircularJointConstruction.lean) takes both tori close enough to the axis that the field strengths at angles $0$ and $\pi$ remain distinct. Their axis limits are 1 and 3. [Comparing the jump at these points](../../PlasmaLean/Design/CircularPressureObstruction.lean) rules out every pair of constant rescalings of $B$ for a nonzero jump.

The [core obstruction](../../PlasmaLean/Design/CircularCoreObstruction.lean) goes further under explicit hypotheses. Suppose a compact region $D$ is the closure of its interior and contains the interface. Suppose $B$ and the proposed continuous inner field $C$ on $D$ pair to zero in the volume integral against every continuous test gradient, allowing arbitrary boundary values. Finally assume $C-aB=\nabla u$ on $D$ for some constant $a$ and single-valued potential $u$. Testing with that gradient gives

$$
\int_D \|C-aB\|^2=0 .
$$

Continuity gives $C=aB$ throughout $D$. Prescribing the mean $LB$ then forces $O=(2L-a)B$ on the surface. Hence $p_i=p_o$. The weak no-flux and exactness hypotheses have not been derived for all possible core fields. This is an obstruction to the fixed-mean construction under those hypotheses, with no general nonexistence claim.

The [stepped-pressure approach of Enciso, Luque and Peralta-Salas](https://arxiv.org/abs/2104.08149) motivates keeping the inner field fixed and solving for exterior data. Here that requires a nonlinear correction to the next section's one-sided result, followed by an extension proof. Confinement and transform remain proved for the original field only.

## First-order pressure matching on each bounding torus

The [pressure trace theorem](../../PlasmaLean/Design/CircularPressureTrace.lean) applies separately to both tori in [confined_construction](../../PlasmaLean/Design/CircularConfinedConstruction.lean). Write $K$ for either parametrization, $B$ for the unit-amplitude field on it and $\delta$ for half the desired change in squared field strength. Lean constructs a periodic $C^1$ tangent vector field $X$ and a constant $M>0$ independent of amplitude and jump. For every $L>0$ and every real $\delta$,

$$
B\cdot X=1,\qquad
0\leq \|LB+(\delta/L)X\|^2-\|LB\|^2-2\delta
=(\delta/L)^2\|X\|^2\leq M(\delta/L)^2 .
$$

The correction has zero poloidal circulation. In fact its pullback satisfies $X\cdot dK=dF$ for a $C^{11}$ potential on the angular cover. Its poloidal increment vanishes and its toroidal increment is a positive constant. This allows a nonzero period even when the derivative along the field is everywhere positive.

### Solving the equation

1. The [iteration limit](../../PlasmaLean/Design/CircularStageLimit.lean) and suspended parametrization retain 17 derivatives. In the original angles the [positive clock](../../PlasmaLean/Design/CircularTorusClock.lean) $f$ satisfies $(\partial_t+\iota\partial_x)K=f B$.
2. Put $J(x,t)=\int_0^t f(x+u\iota,u)\,du$. The [return equation](../../PlasmaLean/Design/CircularPressurePrimitive.lean) gives a periodic $V$ and $m>0$ with $V(x+2\pi\iota)-V(x)=J(x,2\pi)-m$. Thus $F(x,t)=V(x-t\iota)+J(x-t\iota,t)$ [has the required periods](../../PlasmaLean/Design/CircularClockLift.lean) and derivative $f$ along the straight flow.
3. [Relabelling](../../PlasmaLean/Design/CircularRelabelPressure.lean) carries both derivative identities to the physical winding coordinates. Inverting the [surface Gram matrix](../../PlasmaLean/Design/CircularSurfaceGradient.lean) gives $X$. Periodicity and compactness bound its norm uniformly on the cover.

This solves the linearization of the [Hamilton–Jacobi interface problem](https://www.sciencedirect.com/science/article/abs/pii/S0375960110007000). The squared norm of the correction remains in the nonlinear equation. The proof supplies neither exact finite-jump balance nor an extension to another vacuum region. The magnetic and particle confinement statements below concern the original vacuum field.

## All-time field lines in two nested open regions

[Flow.confined_construction](../../PlasmaLean/Design/CircularConfinedConstruction.lean) adds two invariant open regions to the same embedded C1 and thermal construction. Fix any outer radius $0<\varepsilon<1$ in units of the axis radius. For each torus define its core as the path component of its complement containing the point $(1,0,0)$ on the magnetic axis. With $a,b$ the minimum distances of the inner and outer tori to the axis and $D_\rho$ the open tube of radius $\rho$, Lean proves

$$
D_a\subseteq C_{\rm inner}\subseteq D_{b/2},\qquad
D_b\subseteq C_{\rm outer}\subseteq D_\varepsilon.
$$

The [inner closure and the entire inner torus](../../PlasmaLean/Design/CircularNestedCores.lean) lie in the outer core. Both regions are open and path connected, with compact closure in the vacuum domain. For every positive amplitude and **every starting point in either core** there is a unique Cartesian field line $\gamma'=B_L(\gamma)$ for all real parameters. It stays in that core in both directions. The two species' partial guiding-centre solutions stay in the inner core through the specified finite horizon. The all-time statement concerns magnetic field lines only.

### Why a path cannot escape

1. [Cartesian tube geometry](../../PlasmaLean/Design/CircularCartesianTube.lean) gives paths from the reference point to every point closer to the axis than the torus minimum. For the opposite inclusion, stop a hypothetical escaping path at its first contact with the outer tube. This keeps it away from the vertical axis, so it has a [continuous cylindrical angle](../../PlasmaLean/Design/CircularPathAngle.lean).
2. In the moving meridional plane, subtract the moving point from the section curve. The difference never vanishes along a path in the complement. Its continuous argument retains degree one by [invariance of winding](../../PlasmaLean/Design/CircularMovingWinding.lean). Thus at each time some point of the section lies farther out along the ray from the axis through the moving point. [First contact](../../PlasmaLean/Design/CircularCore.lean) contradicts the upper bound on the torus radius. This argument permits more than one intersection with a ray.
3. A [local inverse clock](../../PlasmaLean/Theory/Contract/FieldTorusBarrier.lean) turns the straight angular path on the torus into a Cartesian field line. ODE uniqueness then prevents crossing in either direction. Every segment of a local solution beginning in the core supplies a path in the complement. [Compact continuation](../../PlasmaLean/Design/CircularConfiningCore.lean) gives global existence and uniqueness.
4. For the thermal contracts every partial solution has radius below $\beta\alpha a<a$. This places it in $D_a$ and therefore in the inner core.

The result gives vacuum confinement over open regions. The proof uses two bounding tori and does not construct a foliation of the volume between them. In the static isotropic model a curl-free field has zero bulk current, so force balance forces the pressure gradient to vanish. A nontrivial pressure profile or a pressure jump needs additional work.

## Embedded C1 and both thermal contracts on one field

[Flow.joint_construction](../../PlasmaLean/Design/CircularJointConstruction.lean) proves the project's EmbeddedCurrentFreeTransform predicate for the two separated tori, with $I_{\max}=0$ and $\iota_{\min}=1/3$. Choose any positive outer radius. The proof fixes the field geometry and the two surfaces before the species and pulse duration. For the local windows specified below, choose a positive integer $N$. For all sufficiently large amplitudes the same field satisfies embedded C1 and both BandContract instances through $N$ times a common upper bound on the longitudinal reference periods. The [magnetic conclusion alone](../../PlasmaLean/Design/CircularSeparatedTori.lean) works for every positive amplitude, every positive vacuum permeability and independent choices of toroidal angle for the two current loops.

The magnetic theorem covers two surfaces. It gives no volume-filling foliation. C2 still needs review against an independently specified physical population and device scale. The construction assumes a collisionless vacuum model and does not establish finite-pressure stability, operating temperature or a finite coil realization.

## Two disjoint irrational field tori in the thermal construction

[Construction.separated_torus_construction](../../PlasmaLean/Design/CircularTorusConstruction.lean) retains the twist, magnetic stability and thermal conclusions. Given any outer radius $\varepsilon>0$, it supplies two [field tori](../../PlasmaLean/Design/CircularSeparatedTori.lean) for the same vacuum field and every positive amplitude. Both satisfy the project’s EmbeddedTorus predicate. The parametrizations are $C^2$, injective modulo periods and have injective differentials everywhere. Both carry irrational straight-line slopes. Let $a,b$ denote their respective minimum distances to the unit circle. Compactness gives points attaining both minima. Every inner radius lies in $[a,b/2)$ and every outer radius in $[b,\varepsilon)$, with $a,b>0$. The two-species theorem uses this same $a$ to set the excursion and radial spread. Thus the trajectories have smaller radial distance than every point on either surface.

### From a section to a torus

Let $Z$ be the periodic parametrization of a rotating section and $\sigma$ its shift under a full field-line turn. The small divisor bound excludes every resonance $n\sigma=2\pi k$ for $n>0$, giving [irrationality](../../PlasmaLean/Design/CircularIrrationalShift.lean) of $\iota=\sigma/(2\pi)$. With $u(z,t)$ the angular field-line flow, take the representative $t\in[0,2\pi)$ of $\varphi$ and use

$$
Y(x,\varphi)=u(Z(x-t\iota),t),\qquad R=1+Y_1,\quad z=Y_2.
$$

On overlaps [ODE uniqueness](../../PlasmaLean/Design/CircularTurnChart.lean) identifies the negative-time chart at the return with the preceding arc. The shift cancels the change of representative. This gives a [continuous parametrization across the seam](../../PlasmaLean/Design/CircularSuspension.lean). Along $(x+s\iota,\varphi+s)$ the launch label is locally constant, so the curve has the correct derivative even with only continuity of $Z$. The [Cartesian derivative](../../PlasmaLean/Design/CircularTorusFlow.lean) is parallel to the actual scaled field. At each angle uniqueness distinguishes the launch labels. Section injectivity modulo the period therefore gives a [closed embedding](../../PlasmaLean/Design/CircularIrrationalTorus.lean).

### Twice differentiable embeddings

The [stage bounds](../../PlasmaLean/Design/CircularStage.lean) control derivatives through order 20 by $1/2$. For each $j\le17$, apply the [interpolation estimate](../../PlasmaLean/Design/CircularUniformC2.lean) to the difference of two iterates. The derivative of order $j+3$ is bounded by one. Fix the Fourier cutoff large enough to make the tail smaller than half the error budget. Uniform convergence of the graphs then makes the remaining finite sum small. This gives a uniformly Cauchy sequence of derivatives at each such order. Passing to the derivative limit twice proves $C^2$ regularity.

The [limit theorem](../../PlasmaLean/Design/CircularStageLimit.lean) retains this regularity for both components of the circle solution. The [inverse chart](../../PlasmaLean/Design/CircularSmoothChart.lean) is $C^2$ near the origin, so the [section parametrization](../../PlasmaLean/Design/CircularRotatingSections.lean) is $C^2$. The [overlap argument](../../PlasmaLean/Design/CircularSmoothSuspension.lean) applies to derivatives as well as values. It expresses the parametrization near each point using one smooth angular chart.

For immersion, [FieldTorus.embedded_of_injective_irrational](../../PlasmaLean/Theory/Contract/IrrationalEmbedding.lean) uses the field-line return. If the poloidal derivative vanished at a point, it would vanish at every forward return. Irrational rotation and continuity would force it to vanish on the whole section. The section would then be constant, contradicting injectivity at $0$ and $\pi$. The positive cylindrical radius ensures independence from the toroidal tangent. The [application](../../PlasmaLean/Design/CircularIrrationalTorus.lean) verifies field regularity on the surface using the vacuum domain.

### Winding, rotational transform and loop current

The reference curve for both tori is the unit circle. Write $Y=(R-1,z)$ in the original angular parameters. On the initial section the [coordinate estimate](../../PlasmaLean/Design/CircularSectionDirection.lean) gives
$$
s\big(Y_1(x,0)\cos H(x)-Y_2(x,0)\sin H(x)\big)>0,
$$
where $H$ advances by $2\pi$ in one period and $s\ne0$. Let $A$ be a [continuous argument](../../PlasmaLean/Theory/Fields/PlaneAngleLift.lean) of $Y$ on the parameter plane. Its two period increments are constant integer multiples of $2\pi$. The cosine of $A(x,0)+H(x)$ has fixed nonzero sign. Any nonzero integral winding of this sum would take it through a half-turn by continuity and reverse that sign. Thus the two windings of $A$ are $-1$ and some integer $k$.

The [new labeling](../../PlasmaLean/Design/CircularPhysicalAngle.lean) evaluates the old chart at $(k\varphi-x,\varphi)$. Its poloidal angle winds once in $x$ and zero times in $\varphi$. The [relabeled field-line equation](../../PlasmaLean/Design/CircularRelabel.lean) has slope $k-\sigma/(2\pi)$. The [small-scale selection](../../PlasmaLean/Design/CircularRotatingSections.lean) keeps $\sigma/(2\pi)$ strictly between $3/2$ and $5/3$ uniformly over the allowed action interval, since its limit is $\sqrt{11}/2$. Every integer is therefore at least $1/3$ away. This proves the absolute transform bound without determining the signed value.

The [current proof](../../PlasmaLean/Design/CircularCurrent.lean) splits the scaled field into a purely toroidal term perpendicular to the poloidal loop and the gradient of a single-valued polynomial potential. The second integral vanishes on a closed loop. The project contract applies this calculation to the same embedded surfaces that carry the transform.

## Radial spread compared with a swept magnetic boundary

[Construction.radial_width_construction](../../PlasmaLean/Design/CircularWidthConstruction.lean) puts the thermal bands and a geometric length scale in the same construction. Fix the magnetic geometry first. For a compact section region $K$ around the axis with return-invariant frontier, follow every point on its frontier throughout one full turn. Let $a$ be the infimum of the Euclidean distances from this swept set to the axis.

* [MagneticRadius](../../PlasmaLean/Design/CircularMagneticRadius.lean) includes nonemptiness of the frontier and the greatest-lower-bound property. The [reverse trajectory estimate](../../PlasmaLean/Design/CircularSweptBoundary.lean) keeps the transverse coordinate norm uniformly positive between section hits. At positive cylindrical radius the [exact distance](../../PlasmaLean/Design/CircularAxisDistance.lean) is $\sqrt{x^2+y^2}$ for the radial and vertical offsets $(x,y)$. Thus $a>0$.
* Choose $0<\alpha,\beta<1$ and set the excursion allowance to $r=\alpha a$. [WidthPair](../../PlasmaLean/Design/CircularWidthPair.lean) gives common window bounds for both species with the choices of charges, temperatures and finite horizon described below. The longitudinal reference trajectories stay within $w=\beta r$ of the axis.
* For every reference birth there is an actual Littlejohn orbit through the horizon. For **any** nonempty set of times in that horizon, collect the radii attained at those times by all partial solutions starting at that birth. [WidthBound](../../PlasmaLean/Design/CircularOrbitWidth.lean) proves this set is nonempty, bounded, contained in $[0,w)$ and has diameter at most $w$. This includes the entire pulse and each interval of one reference period within it. The pointwise statement also covers births of measure zero.

For example, $\alpha=1/10$ and $\beta=1/2$ specify a radial allowance of $a/10$ and bound the full radial spread by $a/20$. The windows are chosen after these ratios. The result gives no lower bound on their size as the ratios decrease. The geometric scale is the inner radius of a swept invariant boundary. Identifying that boundary with a device edge would need further proof. The spread bounds radial variation of drifting solutions without assuming that they close after one bounce. It gives no independent asymptotic formula for banana width.

## Two species and a prescribed number of reference bounces

[Construction.thermal_band_construction](../../PlasmaLean/Design/CircularThermalConstruction.lean) combines the magnetic construction with [ThermalPair](../../PlasmaLean/Design/CircularThermalPair.lean) for collisionless Littlejohn guiding centres at zero electric field. The two species see the same vacuum field $B_L=L B$. Positive rescaling preserves the field-line equation. The order of choices matters.

1. Choose two positive masses, an allowed change $r>0$ in distance to the unit circle, a reference tube radius $w>0$ and an energy ceiling $M>0$.
2. The proof gives positive upper bounds on a spatial radius and a normalized pitch half-width. Choose any positive $R,d$ within those bounds and any $0<e_0<e_1\le M$.
3. There is a common upper bound $P>0$ on both species' longitudinal reference periods. Choose any nonzero charges of either sign, positive temperatures in energy units and finite $t>0$. In particular take $t=NP$ for any positive integer $N$.
4. For every sufficiently large $L$, [both band contracts](../../PlasmaLean/Design/CircularPairBand.lean) hold with required fraction one. The threshold may grow with $N$. The theorem gives no numerical threshold or single amplitude for all horizons.

Write $E=mv^2/2+\mu\|B_L(x)\|$ and $\kappa=1/(2-\cos\theta)$. The [spatial support](../../PlasmaLean/Design/CircularWindow.lean) is a closed ball about the mirror point on the axis. The three tests are

$$
\|x-\mathrm{circle}(\theta)\|\le R,\qquad e_0\le E\le e_1,\qquad
\kappa-d\le L\mu/E\le\kappa+d.
$$

The normalized pitch window stays fixed. The interval for $\mu/E$ scales as $1/L$. The [thermal weight](../../PlasmaLean/Theory/Circular/ThermalWeight.lean) is $\|B_L(x)\|\exp(-E/T)$ against $dx\,dv\,d\mu$. Its mass on the window is positive and finite. Every birth there has two regular [arclength mirrors](../../PlasmaLean/Theory/Circular/MirrorArclength.lean). A guiding-centre solution exists through $t$, and every partial solution obeys the radial bound and regularity conditions. Fraction one concerns this local population alone.

The proof uses both velocity signs near the turning point. [Uniform scaling](../../PlasmaLean/Design/CircularUniformScale.lean) bounds the speed scale using the energy ceiling. [Amplitude rescaling](../../PlasmaLean/Theory/Circular/AmplitudeOrbit.lean) trades $(B_L,\mu/L,q)$ for $(B,\mu,Lq)$, and the moment Jacobian cancels the field factor in the [measure](../../PlasmaLean/Theory/Circular/ThermalScale.lean). The positive energy and pitch floors give a lower speed scale. Together with a uniform upper bound on the phase clock this gives the [period estimate](../../PlasmaLean/Design/CircularPeriodWindow.lean). The reference bounces stay within $w$ of the axis. These periods describe longitudinal motion with zero transverse drift. The drifting solutions need not be periodic.

Under the [N-213 review criteria](band-form-fixed-inputs.md), C2 remains open. The width bounds are existential and may shrink with the excursion request. The relative bounds above leave the device scale, field threshold and coverage of an independently chosen population to be established.

## A common field and an open set of confined births

[Construction.birth_pulse_construction](../../PlasmaLean/Design/CircularBirthConstruction.lean) proves the following result in the static collisionless Littlejohn model with zero electric field. It retains the magnetic conclusions, mirror geometry and quartic control freedom below. For **each** selected vacuum field, **every** mass $m>0$ and **every** tube radius $r>0$, there are $C,\eta>0$ and an open set $U$ of strictly positive product volume in position, parallel velocity and magnetic moment. For all $0<|\epsilon|<\eta$, with charge $q=\epsilon^{-1}$, and every birth in this same $U$,

* the moment satisfies $m/4<\mu<4m$ in the chosen normalization,
* a [contract orbit](../../PlasmaLean/Theory/Contract/TrappedBirthBand.lean) exists up to time $C/\epsilon^2$,
* every partial solution through any earlier time has nonzero field, positive parallel effective field and position within distance $r$ of the unit circle at that time.

The [precise quantifiers](../../PlasmaLean/Design/CircularBirthPulse.lean) matter. The constants and open set can depend on the chosen field, mass and radius. The theorem concerns a family of charges with large absolute value in the normalized equations. It gives neither a numerical duration for a particular species nor an infinite-time particle island. The field and birth set stay fixed as the time bound grows. The open set has positive five-dimensional volume, which alone supplies no lower bound on the fraction of a predeclared thermal population.

### Recovering the physical model

Write $Y=(X,v)$, $b=B/\|B\|$, $H=\|B\|+v^2/2$ and $L(Y)[W]=v\,b\cdot W_X$ in the unit-mass, unit-moment system. The [Cartesian equation](../../PlasmaLean/Design/CircularPhysicalForm.lean) tests every displacement $W$ against the velocity $V$,

$$ B\cdot(V_X\times W_X)+\epsilon\big(DL[V]W-DL[W]V\big)=-\epsilon\,dH[W]. $$

1. [Partial field-line transport](../../PlasmaLean/Design/CircularLineFlux.lean) gives the signed magnetic flux in launch coordinates, in both angular directions. The [parallel pullback](../../PlasmaLean/Design/CircularParallelPullback.lean) gives $A\,du+R\,db_0+Q$ where $b_0$ denotes energy, $R=vw\,\partial_{b_0}t$ and the other coefficients are defined below. The [antisymmetric derivative](../../PlasmaLean/Theory/Circular/SkewPullback.lean) cancels the second derivatives of the coordinate change.
2. Testing the [extended equation](../../PlasmaLean/Design/CircularExtendedEquation.lean) in the energy direction fixes the clock $A_{b_0}-R_u+(\partial_{b_0}Q-d_zR)[z']$. At zero scale it reduces to $w(v_{b_0}t_u-v_u t_{b_0})$. Differentiating the energy identity and using the longitudinal phase equations gives a [strictly positive determinant](../../PlasmaLean/Design/CircularPhaseJacobian.lean) at every phase. This avoids dividing by $v$. Compactness gives a [common lower bound](../../PlasmaLean/Design/CircularEnergyClock.lean) $\delta>0$ including at the mirrors.
3. The [state derivative is onto](../../PlasmaLean/Design/CircularChartRank.lean), so all physical test directions occur. Dividing the phase derivative by the clock gives the [Cartesian equation](../../PlasmaLean/Design/CircularGuidingEquation.lean). The [skew form](../../PlasmaLean/Design/CircularSkewRegular.lean) has trivial kernel at these small nonzero scales. Expanding the [momentum derivative](../../PlasmaLean/Design/CircularMomentumCurl.lean) and using the [vector identity](../../PlasmaLean/Design/CircularLittlejohnAlgebra.lean) checks that the unique velocity equals the repository's Littlejohn right-hand side. The [contract bridge](../../PlasmaLean/Design/CircularContractOrbit.lean) uses vacuum curl-freeness to identify $B^*_\parallel=\|B\|$ and local uniqueness along the witness to cover every partial solution.
4. [Inverting the clock](../../PlasmaLean/Theory/Circular/ArcTime.lean) gives at least $2\pi\delta$ time per arc. The [chain](../../PlasmaLean/Theory/Circular/TimedChain.lean) has matching derivatives at its joins. Taking $\lfloor T/\epsilon^2\rfloor+1$ arcs gives an [inverse-square lower bound](../../PlasmaLean/Design/CircularTimeHorizon.lean) for elapsed model time. A [partial first arc](../../PlasmaLean/Design/CircularPartialArc.lean) permits initial phase near the second mirror. Local openness of the state map yields [positive four-dimensional volume](../../PlasmaLean/Design/CircularPhysicalPulse.lean).
5. Set $1/2<c<2$. The [exact scaling](../../PlasmaLean/Design/CircularMomentScale.lean) sends the unit trajectory at inverse charge $mc\epsilon$ to $(X(ct),c\,v(ct))$ with mass $m$, moment $mc^2$ and inverse charge $\epsilon$. The time budget scales by $1/(m^2 c^3)$, bounded below by $1/(8m^2)$. Inverting the scaling by $c=\sqrt{\mu/m}$ gives the open set of births.

The two-species result above uses this confinement argument with a uniform range of moments. Derivation from Lorentz trajectories, collisions, engineering scales, plasma equilibrium and coil realization require additional work.

## A constructed return with drift

[Construction.reduced_drift_construction](../../PlasmaLean/Design/CircularReducedDrift.lean) supplies an actual solution family for the following reduced equation on the energy shell of the same field. It does not assume either primitive identity below. Energy $b$ is fixed on an arc. Write $z=(z_1,z_2)$ for radius offset and height at the launch section and $u$ for phase. Fix mass and magnetic moment at one. The [mirror data](../../PlasmaLean/Design/CircularPhaseData.lean) give turning angles $l,r$ and a positive divided gap $G$. Set

$$t=(l+r)/2-(r-l)\cos(u)/2,\quad
v=(r-l)\sin(u)\sqrt{2G(t,b,z)}/2.$$

At phase $u$ the position is $X(t,z)$ on the field line and $w$ denotes arclength per unit angle. Write $\widehat B$ for the unit magnetic direction. The [phase coefficient](../../PlasmaLean/Design/CircularPhaseDensity.lean) and [label one-form](../../PlasmaLean/Design/CircularPhaseForm.lean) are

$$A=vw\,t_u,\qquad Q[h]=v(w\,d_z t[h]+\widehat B\cdot d_z X[h]),$$

where the last derivative holds $t$ fixed. The launch density $\rho$ is minus the azimuthal field component because the ordered radial and vertical basis has negative azimuthal normal. We define the fixed-energy skew form as

$$\rho\,dz_1\wedge dz_2+\epsilon\,d(A\,du+Q).$$

With $P=d_z A-\partial_u Q$ its phase-normalized characteristic has label equation

$$z'=\epsilon\,\frac{(P_2,-P_1)}
{\rho+\epsilon(\partial_1Q_2-\partial_2Q_1)}.$$

[PhaseCharacteristic](../../PlasmaLean/Theory/Circular/PhaseCharacteristic.lean) proves the kernel equation against every test vector and excludes a pole uniformly over the full cycle. The local shell theorem also verifies $v^2/2=b-|B|$ and $-\pi<t<\pi$. These remain valid at the mirrors, where $v=0$.

[DriftFlow](../../PlasmaLean/Theory/Circular/DriftFlow.lean) constructs solutions, joint continuity and a twice differentiable endpoint map. [DriftVariation](../../PlasmaLean/Theory/Circular/DriftVariation.lean) integrates the differential equation and passes to the limit at zero scale uniformly over phase. The labels freeze in this limit. Since $\int_0^{2\pi}A\,du=2\sqrt2 J$ and $Q$ agrees at the endpoints, [integration of the force](../../PlasmaLean/Theory/Circular/PhaseForce.lean) gives

$$\left.\partial_\epsilon F_\epsilon\right|_0=
\frac{2\sqrt2}{\rho}(\partial_2 J,-\partial_1 J).$$

This is tangent to the action level set. The negative Hessian makes the differential nonzero off the moving maximum. [DriftNontrivial](../../PlasmaLean/Theory/Circular/DriftNontrivial.lean) then excludes an identity return at each fixed nearby off-center launch for every sufficiently small nonzero scale. The scale bound here may depend on the launch.

The [arc estimate](../../PlasmaLean/Theory/Circular/DriftHorizon.lean) is uniform. For every prescribed neighbourhood of $(0,a,0)$ in scale, energy and label, some $T>0$ and one smaller launch neighbourhood work for every cycle $n$ with $n\epsilon^2\le T$ and every phase $0\le u\le 2\pi$. Intersecting the prescribed neighbourhood with the regular shell neighbourhood keeps every arc in the valid chart. The proof combines a quadratic barrier, a second-order action error per cycle and uniform smallness of single arcs.

The next section of the proof in dependency order is the Cartesian pullback and clock argument described above.

## An open band of energies

[Construction.energy_band_construction](../../PlasmaLean/Design/CircularEnergyBand.lean) strengthens the magnetic result below. It preserves the order of choices of the polynomial programs. Each prescribed quartic control integral gives one harmonic vacuum field with all of the following properties.

* Its magnetic axis is stable through every forward turn.
* The one-pass action is jointly smooth to every finite order at the selected energy and launch. There is an open energy interval about $a=2-\cos\theta$ and a common open disk of launch labels with a strictly concave action. Its maximum moves with energy.
* With mass and magnetic moment normalized to one, longitudinal motion on each fixed field line has a nonconstant periodic orbit crossing both mirrors in time. This holds on a product of an open energy interval and an open launch disk. These neighbourhoods and the preceding ones can be intersected.
* For a smooth candidate return satisfying the two primitive identities below, a launch neighbourhood stays confined at section returns for $n\epsilon^2\le T$ with $T>0$. This last implication requires hypotheses on the return.

The first three claims concern the actual polynomial target at zero transverse drift. This earlier theorem supplies no numerical band width, nonzero-drift return, lower bound on physical confinement time, thermal fraction or coil system.

### Removing both moving square roots

Let $x=(b,z)$ consist of the threshold energy and field-line launch label. Write $f(t,x)=b-|B|$ along that field line and $w(t,x)$ for arclength per unit toroidal angle. [Joint smoothness](../../PlasmaLean/Design/CircularJointFlow.lean) follows by adjoining a constant offset to the ODE state and integrating on a fixed time interval. The [simple roots](../../PlasmaLean/Design/CircularEnergyMirrors.lean) $l(x),r(x)$ continue from $-\theta,\theta$ by the implicit function theorem. The proof checks that the accessible set in the full angular window is precisely the interval between them.

[Dividing twice](../../PlasmaLean/Theory/Circular/RootDivision.lean) gives $f=(t-l)(r-t)G$. At each moving zero the divided difference is extended by integration of a derivative. The two simple-root signs give $G>0$ even at the endpoints. With $h=(r-l)/2$ and $t(u)=(l+r)/2-h\cos u$, [the normalized action](../../PlasmaLean/Design/CircularEnergyAction.lean) becomes

$$J(b,z)=\int_l^r w\sqrt f\,dt=\int_0^\pi h^2\sin^2 u\, w(t(u),x)\sqrt{G(t(u),x)}\,du.$$

The [fixed-interval argument](../../PlasmaLean/Theory/Circular/WellSmooth.lean) justifies parameter differentiation at every finite order. The factorization also gives [a regular phase equation](../../PlasmaLean/Theory/Circular/BouncePhase.lean) with $v=h\sin u\sqrt{2G}$ and physical time increment $d\tau/du=w/\sqrt{2G}$. The [positive clock](../../PlasmaLean/Theory/Circular/PhaseClock.lean) has an inverse. [PeriodicBounce](../../PlasmaLean/Theory/Circular/PeriodicBounce.lean) proves $v^2/2=f$, $\dot t=v/w$ and $\dot v=(\partial_t f)/w$ through the two turns without dividing by $v$. The velocity is positive on the outward leg and negative on the return. The normalized $J$ uses a single pass without the factor $\sqrt2$, so the full longitudinal action in this convention is $2\sqrt2\,J$.

### The maximum moves with energy

[The joint construction](../../PlasmaLean/Design/CircularStableQuadratic.lean) retains the directional quadratic limits on the same field as magnetic stability. In the selected launch frame the [Hessian](../../PlasmaLean/Theory/Circular/QuadraticHessian.lean) evaluates to $-2(x^2+y^2)$ on a direction represented by $(x,y)$. Invertibility gives a [branch of critical labels](../../PlasmaLean/Theory/Circular/CriticalBranch.lean) $c(b)$ with $c(a)=0$. Compactness of the unit sphere [bounds the Hessian uniformly](../../PlasmaLean/Theory/Circular/UniformConcavity.lean). Taylor's theorem along the segment from $c(b)$ to a nearby $z$ gives the [common barrier](../../PlasmaLean/Design/CircularPeakBand.lean)

$$J(b,c(b))-J(b,z)\ge m\|z-c(b)\|^2,\qquad m>0.$$

The bound holds for every $b$ in the interval and every $z$ in the common disk. The critical label stays within half its radius. The intervals and radii may depend on the selected field.

### The drift estimate and its hypotheses

[ReturnPrimitive](../../PlasmaLean/Theory/Circular/PrimitiveTangent.lean) assumes a $C^2$ local return $F_\epsilon$ with $F_0$ the identity, a $C^2$ scaled action $S_\epsilon$, a $C^1$ one-form $L$ on the label plane and $\kappa\ne0$. At fixed energy the two identities are

$$d_z S_\epsilon=F_\epsilon^*L-L,\qquad
\partial_\epsilon S_0=L(Y)+\kappa J,\qquad Y=\partial_\epsilon F_0.$$

Commuting mixed derivatives in Lean gives $\kappa\,d_zJ(v)=DL[Y](v)-DL[v](Y)$. Choosing $v=Y$ yields tangency. [Taylor expansion in the drift parameter](../../PlasmaLean/Theory/Circular/StepVariation.lean) then bounds each action loss by $C\epsilon^2$. [PeakFamily.horizon](../../PlasmaLean/Theory/Circular/ActionPulse.lean) uses a larger disk to include the step at a possible first exit. For every prescribed neighbourhood of $(a,0)$ one $T>0$ and one neighbourhood of $(0,a,0)$ work simultaneously for both signs of drift, nearby energies, nearby launches and all $n$ with $n\epsilon^2\le T$.

The direct phase argument above provides tangency and controls excursions for the reduced model. The primitive argument remains an independent sufficient criterion. The all-time route still requires a separate twist analysis.

## The field-line stability theorem

[Construction.stable_axis_construction](../../PlasmaLean/Design/CircularStableConstruction.lean) proves a joint existence result for the harmonic polynomial field. The same field has a strict local maximum of the one-pass action at one mirror threshold, a nonzero magnetic twist and a stable circular axis. For every requested scalar quartic control integral the theorem gives such a field. Identifying that integral with the variation of the physical bounce twist is still open.

* [RotatingSections](../../PlasmaLean/Design/CircularRotatingSections.lean) gives a compact section region in every neighbourhood of the axis point. Its boundary has a continuous parametrization $Z$ of period $2\pi$, injective modulo this period, with $R(Z(t))=Z(t+\Omega)$. The frequency satisfies the divisor bound below with $s\ne0$.
* [NestedSections](../../PlasmaLean/Design/CircularNested.lean) gives a sequence of compact regions with invariant boundaries. Each lies inside the preceding interior, and the sequence eventually lies in any prescribed neighbourhood.
* [StableAxis](../../PlasmaLean/Design/CircularFieldStability.lean) gives, for every $\epsilon>0$, a single launch neighbourhood in which all forward field-line turns and all intervening arcs stay within $\epsilon$ in section coordinates. The arcs solve the angular field-line ODE and retain positive cylindrical radius and density above $1/2$.

These are local, existential statements. They give no numerical launch radius, smooth foliation, guiding-centre confinement, transport rate or finite-coil realization. The proof below uses a direct Lean construction of invariant circles. It requires no external invariant-curve theorem.

## The underlying control construction

The namespace prefix below is `PlasmaLean.Circular`. The [initial control theorem](../../PlasmaLean/Design/CircularTarget.lean) uses the concrete low-frequency example with angular potential $2\phi$, axial strength $2-\cos\phi$, three quadrupole rotations and amplitude $5/2$. It uses dimensionless coordinates and unit major radius. The theorem is existential. It gives no list of numerical coefficients or unique cancellation angle.

The order of choices matters.

1. Select a regular turning angle $0<\theta<\pi$ where both integrated linear responses vanish. In fact the response vanishes in **every** transverse direction. Select the reference frame at an interior angle $s$.
2. Allow arbitrary baseline functions of the complete partial polynomials at the three stages. The first returns a triple of quadratic coefficients. The next two return scalar coefficients.
3. Select a harmonic seed, finite cubic program, magnetic amplitude zero or one, and finite quintic program. Their sum is one harmonic Cartesian polynomial $P$. The field $2\nabla\phi+\nabla P$ satisfies the kernel's vacuum equations off the vertical axis, and the unit circle is a periodic orbit of its unit direction. Its strength and the field-line velocity linearization are proved for this same $P$.
4. On the linearized equation, a nonzero displacement cannot return to itself after any positive integer number of turns. In the response model the corrected quadratic coefficients are $(-1,0,-1)$, the magnetic coefficient is nonzero and the corrected quartic average is one.

The last two coefficients are **defined through the control integrals and supplied baselines**. Proving selection for all baselines avoids assuming their numerical values. It does not prove that these formulas are the increments of the Birkhoff coefficients of the physical maps. The subsequent magnetic normal form resolves the magnetic question. The corresponding bounce identification remains open. The theorem does not quantify over a family of arbitrary energy windows. It implements one interior cancellation for the explicit low-frequency parameters.

## Strict maximum on a common launch disk

[Construction.maximum_action](../../PlasmaLean/Design/CircularMaximum.lean) proves that one selected harmonic vacuum field has a strict local maximum of its actual one-pass action on the plane of launches at angle zero. The threshold is fixed at $2-\cos θ$. One positive radius works simultaneously for all directions, the nonlinear field-line equation, positivity of the radius and angular denominator, and the two simple mirrors. The theorem retains both integral twist constraints. It gives no explicit numerical radius.

In coordinates $z=(x,y)$ at the interior reference angle, let $T$ be the bijective linear change to launch coordinates. Then for each direction

$$\lim_{e\to 0}\frac{A(eTz)-A(0)}{e^2}=-(x^2+y^2).$$

The limit persists when the direction varies with $e$ and tends to $z$. The coefficient is the second-order Taylor coefficient. No assumption of a continuous Hessian on a neighbourhood is required. The proof of the strict maximum uses compactness of the unit sphere to handle sequences of varying directions.

1. [SecondFlow.second_orbit](../../PlasmaLean/Theory/Circular/SecondOrbit.lean) and [Flow.observable_expands](../../PlasmaLean/Design/CircularExpansion.lean) give the uniform angular expansion along a ray. The second displacement solves a driven linear equation with quadratic forcing.
2. [Align.factor and transport](../../PlasmaLean/Theory/Circular/Align.lean) use a cubic change of angle $t\mapsto t+e d(t)$ fixing $\pm π$. At both old mirrors the first variation of the gap becomes zero. On the whole window it now factors as $(\cos t-\cos θ) R(t)$ with continuous $R$.
3. [Clipped.absolute_action](../../PlasmaLean/Theory/Circular/AbsoluteAction.lean) compares the transformed profiles to an auxiliary gap $(\cos t-\cos θ)(1+eR(t))$ and a length density $1+eU(t)$. The auxiliary action expands by exact rationalization. Stationarity removes its linear coefficient. The comparison with the true action uses the two moving-mirror estimates below.
4. [Flow.quadratic_seed and Construction.negative_action](../../PlasmaLean/Design/CircularSelection.lean) reconstruct a single quadratic form from three directions. The earlier relative theorem lets the cubic program cancel that form and impose the negative coefficient above. The higher programs leave this coefficient unchanged.
5. [Flow.stable](../../PlasmaLean/Design/CircularVarying.lean) handles any converging path of directions. [Flow.peak](../../PlasmaLean/Design/CircularPeak.lean) rules out a sequence of counterexamples approaching the axis.

[Construction.action_barrier and Flow.budget](../../PlasmaLean/Design/CircularBarrier.lean) give a quantitative consequence. In the transported frame, using the product norm $\|z\|=\max(|x|,|y|)$, some $r>0$ satisfies

$$\tfrac12\|z\|^2 \le J(z)=A(0)-A(Tz) \le 3\|z\|^2 \qquad (\|z\|<r).$$

For any map $F$ with step size at most $r/2$ and $J(Fz)-J(z)\le δ$ whenever $\|z\|<r/2$, launches within $r/8$ stay strictly within $r/2$ through $N$ returns if $δ\ge0$ and $Nδ\le r^2/16$. The proof includes the possible first exit. This concerns the section only. Physical bounds for the guiding-centre map, excursions between returns, a clock, an energy interval and a thermal population remain to be supplied.

## Magnetic return and the coordinate obstruction

[Construction.magnetic_family](../../PlasmaLean/Design/CircularMagneticFamily.lean) fixes one seed with one cubic correction $p$ and a common mirror threshold. For every real $k$ and every quintic program $b$, the potential $q=p+\mathrm{tail}(k,b)$ retains the strict local maximum and nearby mirrors. The neighbourhood may shrink with the controls.

Let $R_p,R_q$ be the actual full-turn maps in transverse displacement coordinates and $L$ the linear return. Write $[v,w]=v_2w_1-v_1w_2$. [Flow.magnetic_change](../../PlasmaLean/Design/CircularMagneticJet.lean) gives the two-sided limit

$$D(z)=\lim_{e\to0}\left[Lz,\frac{R_q(ez)-R_p(ez)}{e^3}\right]
=4k\int_0^{2\pi}\operatorname{Re}\big((u(t)+i v(t))^4\big)\,dt,$$

where the real part applies to the fourth power of the rotating solution launched at $z$. The [third derivative calculation](../../PlasmaLean/Design/CircularThirdTensor.lean) uses the differentiated vacuum equations. The [forcing identity](../../PlasmaLean/Design/CircularQuarticForce.lean) eliminates the quintic control. A [uniform Taylor estimate](../../PlasmaLean/Theory/Circular/CubicLimit.lean) along the reference ray and [full-turn comparison](../../PlasmaLean/Design/CircularFullTurn.lean) justify the limit before any averaging.

For $\omega=\sqrt{11}/2$ and $E(α)=(2\sqrt\omega\cos α,-\sin α/\sqrt\omega)$, [Flow.return_moment](../../PlasmaLean/Design/CircularMagneticFamily.lean) and the [ellipse average](../../PlasmaLean/Theory/Circular/MagneticAverage.lean) give

$$\frac1{8\pi}\int_0^{2\pi}D(E(α))\,dα=k\,2\pi\frac{6(5/2)^2}{\omega^2}.$$

[Flow.no_coboundary](../../PlasmaLean/Design/CircularMagneticObstruction.lean) excludes any continuous $H$ on the plane making the vector limit equal to $H(Lz)-LH(z)$ for every $z$ when $k\ne0$. Indeed $L$ preserves area and shifts the ellipse parameter by $2\pi\omega$. The paired difference would integrate to zero by periodicity. This rules out absorbing the difference by that cubic equation. The next step handles the quadratic normalization for individual fields.

## A nonzero angular coefficient for one field

[Construction.angular_construction](../../PlasmaLean/Design/CircularAngular.lean) chooses one amplitude $k\in\{0,1\}$ before the last program is specified. For every requested value of the quartic bounce integral there is a finite quintic program realizing that value. The resulting field has a strict local maximum of the actual one-pass action and two nearby simple mirrors at the common threshold. Its magnetic return has the same nonzero mean angular coefficient for all those choices. The program for selecting $k$ is existential.

Write $R$ for the full-turn return, $L$ for its linearization and $T(z)=z+Q(z)+H(z)$ for a coordinate correction. Here $Q$ is quadratic and $H$ continuous and homogeneous of degree three. [Normalizes](../../PlasmaLean/Design/CircularStraightening.lean) means that for every fixed launch direction $z$,

$$\lim_{e\to0}e^{-3}\big(T(R(ez))-L(T(ez))\big)=C(z).$$

* [Third-order expansion](../../PlasmaLean/Design/CircularThirdExpansion.lean) supplies the coefficients of a single return. A [local cubic estimate](../../PlasmaLean/Theory/Circular/ThirdTaylor.lean) gives the [residual of the trial trajectory](../../PlasmaLean/Theory/Circular/ThirdTrial.lean). The [trajectory comparison](../../PlasmaLean/Theory/Circular/ThirdOrbit.lean) uses this residual on the full turn. The [driven solutions](../../PlasmaLean/Design/CircularThirdDriven.lean) depend continuously on launch direction.
* [Quadratic centralizer](../../PlasmaLean/Design/CircularQuadraticCentralizer.lean) and [quadratic inverse](../../PlasmaLean/Design/CircularQuadraticInverse.lean) prove uniqueness and existence of the cancelling $Q$. The [normalization](../../PlasmaLean/Design/CircularNormalize.lean) with $H=0$ gives a continuous $C$. Thus the universal statement over normalizations has a witness.
* [Normalized slope](../../PlasmaLean/Design/CircularNonlinear.lean) compares any two such normalizations with continuous residuals, even for different amplitudes and quintic programs. With $E$ the preceding ellipse, put $m=(8\pi)^{-1}\int_0^{2\pi}[LE(α),C(E(α))]dα$. The difference $m_k-m_l$ equals $(k-l)300\pi/11$. The choices zero and one therefore give at least one $|m|\ge150\pi/11$.

[The signed phase theorem](../../PlasmaLean/Design/CircularPhase.lean) compares $x=L(T(eE(α)))$ to $y=T(R(eE(α)))$. The angle is measured clockwise after rescaling the ellipse to a circle. Its local formula is

$$\Delta(α,e)=\arctan\frac{[x,y]}{(B/A)x_1y_1+(A/B)x_2y_2}.$$

The denominator is positive for each fixed $α$ and sufficiently small nonzero $e$. After division by $e^2$ it tends to $AB=2$. The signed phase satisfies

$$\frac1{2\pi}\int_0^{2\pi}\left(\lim_{e\to0}\frac{\Delta(α,e)}{e^2}\right)dα=2m,\qquad |2m|\ge300\pi/11.$$

This averages directional limits in the stated normalization. No limit is exchanged with integration. The bound gives neither a numerical launch radius nor a pointwise sign for all directions. The next results give a normal form and derivative estimates. An invariant-curve theorem still requires geometric hypotheses on the section map. The prescribed bounce integral also needs an identification with the physical particle twist.

## Magnetic twist in local coordinates

[Construction.magnetic_twist_construction](../../PlasmaLean/Design/CircularMagneticTwist.lean) strengthens the preceding mean result. It chooses $θ,s,A,B,τ,p,k$ before the desired scalar bounce response $y$. For each $y$ a quintic program $b$ gives one harmonic field with both a strict action maximum at threshold $2-\cos θ$ and a nonzero magnetic twist. The field and its local chart may depend on $y$. The amplitude $k$ is zero or one.

Write $R$ for its one-turn map and $L$ for the linear return. Put

$$I(x)=\frac12\left(\frac BA x_1^2+\frac AB x_2^2\right),\qquad J(x)=\left(\frac AB x_2,-\frac BA x_1\right).$$

The ellipse $E(α)$ has $I=1$ and $J$ points along increasing $α$. [Flow.MagneticTwist.normal_form](../../PlasmaLean/Design/CircularNormalForm.lean) gives a smooth coordinate change $T$ tangent to the identity and locally invertible at zero. In the new coordinates,

$$T R T^{-1}(x)=Lx+τ I(x) J(Lx)+o(\|x\|^3),\qquad |τ|\ge 300\pi/11.$$

The remainder is a limit in the full plane. For the original launch $e E(α)$, the [phase and radial estimates](../../PlasmaLean/Design/CircularUniformTurn.lean) hold uniformly in $α$. The signed phase of $T R(e E(α))$ relative to $L T(e E(α))$ is $τe^2+o(e^2)$. The change in $I$ between these two outputs is $o(e^4)$.

### Why the angular coefficient is constant

1. [Cubic interpolation](../../PlasmaLean/Design/CircularCubicExpansion.lean) constructs a homogeneous polynomial from four driven solutions. [Compact launch estimates](../../PlasmaLean/Design/CircularUniformCubic.lean) and [joint limits](../../PlasmaLean/Design/CircularJoint.lean) allow the direction to vary as the amplitude tends to zero.
2. On the finite-dimensional space of cubics use $\mathcal A H=H\circ L-L\circ H$. If $G=\mathcal A H$ commutes with $L$, the scalar product of $H(Lz)$ and $G(z)$ in the invariant metric increases by $\|G(z)\|^2$ at each turn. Its maximum on a compact joint level set [forces this increment to vanish](../../PlasmaLean/Design/CircularSemisimple.lean). Consequently $\mathcal A$ is injective and hence surjective on its own range. This [splits off the commuting residual](../../PlasmaLean/Design/CircularCubicOperator.lean) after a cubic coordinate change.
3. Irrational rotation makes both [scalar components of that residual](../../PlasmaLean/Design/CircularElliptic.lean) constant along the ellipse. The signed phase coefficient therefore equals its mean $2m$. The [chart](../../PlasmaLean/Design/CircularChart.lean) is a local homeomorphism by the inverse function theorem.

### Why the radial coefficient vanishes

The physical density $d$ on the section is the azimuthal field component. The [cylindrical divergence equation](../../PlasmaLean/Design/CircularFlux.lean), [transport identity](../../PlasmaLean/Design/CircularFluxTransport.lean), [off-axis variational equation](../../PlasmaLean/Design/CircularVariation.lean) and [determinant calculation](../../PlasmaLean/Theory/Circular/Liouville.lean) give [the exact equality](../../PlasmaLean/Design/CircularJacobian.lean) $d(Rz)\det DR(z)=d(z)$ for every sufficiently small launch. The [reverse turn](../../PlasmaLean/Design/CircularReturnInjective.lean) supplies a local right inverse, and ODE uniqueness gives local injectivity.

A nonzero radial coefficient would make $I\circ T$ [strictly increase or strictly decrease](../../PlasmaLean/Design/CircularRadialDrift.lean) throughout a punctured neighbourhood. The [change-of-variables argument](../../PlasmaLean/Theory/Circular/NoAttractor.lean) excludes both signs. It integrates the test function $\max(c-I(Tz),0)$ against $d(z)$ with $c>0$ small enough that the support in the chosen compact set and its image lies in their intersection. The integrals agree by the Jacobian identity. Strict drift would make them unequal.

The proof uses flux in the original section. It leaves open whether the polynomial chart carries that flux to standard area.

### Uniform estimates after rescaling

[Flow.return_smooth](../../PlasmaLean/Design/CircularSmoothReturn.lean) gives each prescribed finite order of differentiability at the origin. The [endpoint proof](../../PlasmaLean/Theory/Circular/SmoothEndpoint.lean) inducts on the derivative order by adjoining the linearized flow to the state. [Smooth division](../../PlasmaLean/Theory/Circular/SmoothDivision.lean) integrates a derivative along the scale coordinate. [Four applications](../../PlasmaLean/Theory/Circular/FourthFactor.lean) factor the cubic error at $sz$ as $s^4 U(s,z)$. The little-o bound forces the lower coefficients to vanish.

Fix a compact set $S$ with $I>0$, for example $1\le I\le 4$. [Flow.MagneticTwist.annulus](../../PlasmaLean/Design/CircularAnnulus.lean) gives functions $U,P,Q$ such that, writing $Y=Lz+s^2\tau I(z)J(Lz)+s^3U(s,z)$,

$$T R T^{-1}(sz)=sY,\qquad I(Y)=I(z)+s^3P(s,z),$$

$$\operatorname{angle}(Lz,Y)=s^2\tau I(z)+s^3Q(s,z).$$

The angle is relative to the linear return. A positive ellipse dot product selects its local clockwise branch. For each finite $n$ there are $\delta,C>0$ bounding all derivatives of $(U,P,Q)$ through order $n$, including order zero, on $[-\delta,\delta]\times S$. The scale derivative is included. Both constants may depend on $S$ and $n$.

### Why the boundary must meet its return

[Flow.intersection](../../PlasmaLean/Design/CircularIntersection.lean) gives a single neighbourhood that works for **all** compact connected regions containing a neighbourhood of zero and having connected boundary. A [local inverse](../../PlasmaLean/Design/CircularLocalReturn.lean) follows from smoothness and determinant one at zero. The boundary of the image is the image of the boundary. Disjoint boundaries would imply that [one region lies in the interior of the other](../../PlasmaLean/Theory/Circular/Boundary.lean). The open gap would have strictly positive flux, contradicting [equality of the weighted integrals](../../PlasmaLean/Theory/Circular/FluxVolume.lean).

[Flow.MagneticTwist.annulus_intersection](../../PlasmaLean/Design/CircularAnnulusIntersection.lean) transports intersection to the same rescaled return as the derivative bounds. The interior of a tested region may leave the annulus. Its maximum norm is controlled by its boundary, so the entire region still fits inside the coordinate chart after scaling. No standard-area hypothesis on that chart enters the argument.

### A periodic lift with an arbitrarily small perturbation

Write $X(\alpha,I)=\sqrt I\,E(\alpha)$ where $E$ is the invariant ellipse. The axes satisfy $AB=2$. For any fixed strip $0<l\le I\le u$, [Flow.MagneticTwist.small_twist](../../PlasmaLean/Design/CircularSmallTwist.lean) gives a periodic error $D_s$ and the lift

$$F_s(\alpha,I)=(\alpha+2\pi\omega+s^2(\tau I+D_{s,1}(\alpha,I)),\ I+s^2D_{s,2}(\alpha,I)).$$

[Exact reconstruction](../../PlasmaLean/Design/CircularTwistLift.lean) gives $T R T^{-1}(sX(x))=sX(F_s(x))$ for every angular representative. The output action is positive. For every finite $n$ the $C^n$ norm of $D_s$ on a fundamental rectangle tends to zero. [Every continuous periodic graph](../../PlasmaLean/Design/CircularPolarGraph.lean) in the strip is the boundary of a section region in the plane. Its lifted image therefore meets the graph.

**Alternative informal argument using an external theorem.** [Ortega, Appendix, Theorem 9 and Remark 1](https://d-nb.info/1328166988/34#page=19) treats a fixed rotation, a small twist parameter and a small $C^4$ perturbation inside that parameter. Use the strip $[1,5]$, parameter $s^2$ and twist function $|\tau| I$. For negative $\tau$ conjugate by $(\alpha,I)\mapsto(-\alpha,I)$, reversing the constant rotation and the angular error. Choose the fixed theorem bound large enough for the twist function, its derivatives and $1/|\tau|$. Then shrink $|s|$ for the perturbation bound. Component partial derivatives are bounded by the multilinear operator norms on coordinate vectors.

The theorem asks for intersection of essential Jordan curves. Under $X$, an essential simple loop surrounds zero by its nonzero winding. By the Jordan curve theorem the closure of the bounded component is compact and connected with precisely that loop as boundary. This is one of the regions covered by the annulus intersection proof. Hence the external theorem gives invariant curves on arbitrarily small scales. Choosing $5s_{j+1}^2<s_j^2$ separates successive action intervals. Pullback through the chart gives nested magnetic section curves. This argument uses external mathematics for the Jordan curve and small-twist steps. It does not prove the general translated-graph assertion for perturbations without intersection.

### The Lean circle equation

[TranslatedGraph](../../PlasmaLean/Design/CircularTranslatedGraph.lean) allows the image of a periodic graph to have a constant action offset. Intersection forces this offset to vanish. The angular lift on the graph is continuous and commutes with translation by $2\pi$, hence is [onto](../../PlasmaLean/Theory/Circular/DegreeOne.lean). This gives equality of the image with the original graph. [Invariant boundaries](../../PlasmaLean/Design/CircularInvariantCurves.lean) then give [all-turn stability](../../PlasmaLean/Design/CircularFieldStability.lean) by trapping the interior component containing zero and controlling the intervening arcs.

[Flow.good_frequency](../../PlasmaLean/Design/CircularGoodFrequency.lean) chooses $r\in[2,4]$ for every sufficiently small nonzero scale. For $\Omega=2\pi\omega+s^2\tau r$ it proves

$$q|e^{iq\Omega}-1|\ge s^2|\tau|/(4\pi)\qquad(q=1,2,\ldots).$$

In the interval $[a,b]$ of possible rotation numbers $\Omega/(2\pi)$, take $N=\lceil 1/(b-a)\rceil$ and $m=\lceil Na-\sqrt2\rceil$. Then $(m+\sqrt2)/N$ lies in that interval. [The integer estimate](../../PlasmaLean/Theory/Circular/SmallTwistFrequency.lean) and [the chord inequality](../../PlasmaLean/Theory/Circular/SmallDivisor.lean) give the bound.

[CircleProblem](../../PlasmaLean/Design/CircularConjugacy.lean) asks for an invertible lift $H(t)=t+U(t)$, action $r+V(t)$ with $|V|\le1$, and constant $c$. With $\Delta W=W(t+\Omega)-W(t)$, the equations are

$$\Delta U=s^2(\tau V+a),\qquad \Delta V=s^2(b-c),\qquad
(a,b)=D_s(H(t),r+V(t)).$$

[CircleEquation.solve_series](../../PlasmaLean/Design/CircularLinearSeries.lean) solves the linear problem for supplied Fourier data $a,b$ with the stated weighted absolute summability. The means fix $c=b_0$ and $V_0=-a_0/\tau$. Each nonconstant mode costs at most $4\pi q/|\tau|$ per inversion, with two inversions in the angular correction. Taking real parts supplies both sine and cosine. The loss of two frequency powers prevents a direct contraction estimate in a fixed norm from these bounds alone. The next results address the nonlinear error and the passage to a limit. The uniform estimates below discharge the nonlinear hypothesis of MagneticTwist.stable_of_circle. No invariant-curve axiom was added.

### Correcting an approximate circle

[MagneticTwist.correctable](../../PlasmaLean/Design/CircularFirstStep.lean) proves that the actual magnetic return admits a first correction at every sufficiently small nonzero scale. It uses ten derivatives of the periodic error. There is no assumption of a Fourier representation or a pre-existing invariant graph in this result.

Write $\lambda=s^2$ and use a superscript $+$ for translation by $\Omega$. For an approximate lifted embedding $X$ and translation parameter $c$, write

$$R=F_s(X)-X^+-\lambda c e_2,\qquad W=X',\qquad v=W\xi+e_2 h.$$

The shifted tangent has slope $p=W_2^+/W_1^+$. Put $k=(\tau,0)+DE_s(X)e_2$ where $E_s$ denotes the small periodic error inside the twist factor. [FrameStep](../../PlasmaLean/Design/CircularNewtonFrame.lean) solves for two periodic functions and a scalar $b$ by imposing

$$W_1^+(\xi^+-\xi)=R_1+\lambda k_1 h,\qquad
h^+-A h=R_2-pR_1-\lambda b,\qquad A=1+\lambda(k_2-p k_1).$$

The resulting defect at $(X+v,c+b)$ is exactly

$$\xi R'+\lambda(E_s(X+v)-E_s(X)-DE_s(X)v).$$

[FrameStep.quadratic](../../PlasmaLean/Design/CircularNewtonEstimate.lean) bounds its norm by $2\lambda a^2$ if $|\xi|,\|v\|\le a$, $\|R'\|\le\lambda a$, both actions are in $[1,5]$ and the second derivative bound is at most one. A bound on the old defect alone does not control its derivative.

### Solving for the correction

[Periodic Fourier inversion](../../PlasmaLean/Design/CircularQuantitative.lean) solves $v^+-\mu v=\lambda(f-\bar f)$ for $\mu\ge1/4$ with $\|v\|_\infty\le K(\tau)\|f^{(3)}\|_\infty$. The constant is uniform in scale, rotation satisfying the divisor bound and multiplier. [Regularity transfer](../../PlasmaLean/Design/CircularCenteredRegular.lean) gives $k$ derivatives for a continuous solution when the forcing has $k+3$. The proof integrates the solutions of differentiated equations. It uses periodicity and density of irrational shifts to handle the constant ambiguity.

[The frame solver](../../PlasmaLean/Design/CircularCorrection.lean) first solves for a positive function $g$ with $A g=\mu g^+$ by centering $\log A/\lambda$ and exponentiating. Substituting $h=g\eta$ gives

$$\eta^+-\mu\eta=\lambda(B-Pb),\qquad \xi^+-\xi=\lambda(D+C\eta),$$

where $P=1/g^+$, $B=(R_2-pR_1)/(\lambda g^+)$, $C=k_1g/W_1^+$ and $D=R_1/(\lambda W_1^+)$. Solve the centered normal equations for $B,P$ to get $w,z$ and set $\eta=w-bz+t$. With $d=(1-\mu)/\lambda$ the two means require

$$\bar P b+dt=\bar B,\qquad -\overline{Cz}b+\bar C t=-\overline{D+Cw}.$$

The determinant is $\overline{C(\bar P+dz)}$. Because $P>0$, [an extremum argument](../../PlasmaLean/Design/CircularPositiveResponse.lean) shows $\bar P+dz>0$ pointwise. Thus [a fixed nonzero sign of the shear](../../PlasmaLean/Design/CircularMeanSign.lean) suffices for invertibility, including $\mu=1$. This avoids division by $1-\mu$. The base circle $X(t)=(t,r)$ satisfies the required sign and regularity hypotheses by [base_factors](../../PlasmaLean/Design/CircularFrameFactors.lean) and [base_data](../../PlasmaLean/Design/CircularBaseData.lean).

### Smoothing and convergence

For a unit-mass convolution $S$, put $Lv=(\tau v_2,0)+DE_s(X)v$. [The smoothed update](../../PlasmaLean/Design/CircularSmoothing.lean) replaces $v$ by $Sv$ and has defect

$$(1-S)R+S(\xi R')+\lambda\big(L(Sv)-S(Lv)+E_s(X+Sv)-E_s(X)-DE_s(X)Sv\big).$$

Here convolution commutes with the rigid shift. Consequently the failure of $L$ to commute with smoothing carries the factor $\lambda$. [The Dirichlet kernel](../../PlasmaLean/Design/CircularDirichletModes.lean) retains precisely the modes through $N$. [Spectral approximation](../../PlasmaLean/Design/CircularCutBound.lean) gives a uniform tail bound $M/(N+1)^m$ for periodic functions with $m+2$ continuous derivatives. The constant depends on the function.

Specifically, suppose the tail constants for $R,v,Lv$ are $\lambda A_0,B_0,C_0$, and $\|\xi R'\|_\infty\le\lambda J$. With $\epsilon$ bounding the first and second derivatives of $E_s$, the new defect divided by $\lambda$ is at most

$$\frac{A_0+(|\tau|+\epsilon)B_0+C_0}{(N+1)^m}+(1+2N)J+\epsilon\|Sv\|^2.$$

[Iteration.solution](../../PlasmaLean/Design/CircularIteration.lean) proves convergence for exact frame updates with a summable budget of at most $1/2$ covering increments, angular Lipschitz changes and scaled defect derivatives. This theorem concerns the unsmoothed recurrence. For smoothed updates the separate [circle_limit](../../PlasmaLean/Design/CircularCircleLimit.lean) applies once the increment, injectivity and vanishing error bounds are supplied. The new smoothed iteration constructs the sequence from a uniform estimate on a single correction.

### A single-step criterion for stability

Use $X(t)=(t,r)+Y(t)$ and $D_sY=(Y^+-Y)/s^2$. [Stage.rescaled](../../PlasmaLean/Design/CircularStageReduction.lean) gives

$$\|R/s^2\|_\infty=\|(\tau Y_2,0)+E_s(X)-D_sY-ce_2\|_\infty\le k^{-64}.$$

[Stage](../../PlasmaLean/Design/CircularStage.lean) tracks this difference separately so that taking derivatives need never introduce an uncontrolled $s^{-2}$. At size $k$ the bounds for $Y$ through order 20 and for $|c|$ are $\delta-1/k$. At every order $j$ the bounds for $Y$ and $D_sY$ are respectively $k^{\max(j-12,0)}$ and $k^{j+2}$.

[Estimates.advance](../../PlasmaLean/Design/CircularAdvance.lean) projects the vector correction to frequencies at most $N=\lfloor k^{3/2}\rfloor$ and takes the next size to be $N+1$. The [required input](../../PlasmaLean/Design/CircularStageResidual.lean) is a frame solution with $\|v\|_\infty,|b|\le k^{-52}$ and $\|\xi R'\|_\infty\le s^2 k^{-104}$. The three periodic functions $R/s^2,v,Lv$ must also have 258 continuous derivatives with derivative of order 258 bounded by $k^{276}$. Here $Lv=(\tau v_2,0)+DE_s(X)v$. The cutoff controls the high derivatives of the new graph and the discarded tails simultaneously. The new defect is bounded by $s^2/(N+1)^{64}$.

[StepProblem.circle](../../PlasmaLean/Design/CircularAdvance.lean) starts with $Y=c=0$ after shrinking the allowed perturbation. Sizes at least double and the increments are bounded by $1/k^2$. The [limit proof](../../PlasmaLean/Design/CircularStageLimit.lean) produces a translated circle. Magnetic intersection eliminates the translation, giving [MagneticTwist.stable_of_step](../../PlasmaLean/Design/CircularStageReduction.lean) under the seed and twist hypotheses.

StepProblem is a sufficient hypothesis. For fixed nonzero twist one needs positive $\delta,\epsilon$ and a threshold $K$ working uniformly for all sufficiently small nonzero scales, good frequencies, permitted $C^{300}$ errors and stages of size $k\ge K$. [low_residual](../../PlasmaLean/Design/CircularLowResidual.lean) gives a useful intermediate estimate. If the periodic scaled defect has derivatives through order 220 bounded by $k^{j+3}$, its stage supremum bound implies bounds of $k^{-53}$ through order six for large $k$. The composition estimate is proved below.

### Solving the frame equations along moving graphs

[MagneticTwist.moving_corrections](../../PlasmaLean/Design/CircularMovingCorrections.lean) treats the actual magnetic return in one chart. Set $\delta=1/(16(|\tau|+1))$. For any prescribed minimum initial size, choose $k$ above it with $1/k\le\delta$. At every sufficiently small nonzero scale there is a good frequency with a flat initial stage at size $k$. Every admissible stage at that frequency, including a curved graph, admits a continuous periodic solution of the frame equations. The angular component is normalized by $\xi(0)=0$ since adding a constant leaves the equations unchanged.

The [sign estimates](../../PlasmaLean/Design/CircularMovingSigns.lean) use $W_1\ge 1/2$ and $|p|\le 2\delta$. For $\epsilon\le 1/8$ and $\epsilon<|\tau|$, the normal multiplier is positive, its scaled logarithm has absolute value at most $1/2$, and the shear has the sign of the twist. [Moving data](../../PlasmaLean/Design/CircularMovingData.lean) verifies the periodic differentiability assumptions for the signed solver. For future higher derivative estimates, [logRatio](../../PlasmaLean/Design/CircularLogRatio.lean) removes the apparent singularity of $\log(1+s^2 a)/s^2$ by writing it as $a\,\mathrm{logRatio}(s^2 a)$ with a function analytic at zero.

[residual_bounds](../../PlasmaLean/Design/CircularResidualBounds.lean) gives, uniformly for large $k$, $s\ne0$ and $\epsilon\le1$,

$$\|\partial^j(R/s^2)\|_\infty\le k^{j+3}\quad(0\le j\le300),\qquad
\|\partial^j(R/s^2)\|_\infty\le k^{-53}\quad(0\le j\le6).$$

The [composition bound](../../PlasmaLean/Design/CircularComposed.lean) is $j!\epsilon k^j$, so one threshold absorbs all factorials. Interpolation yields the second estimate. Since $v_1=\xi W_1$, the desired correction bound implies $|\xi|\le 2k^{-52}$ and hence $\|\xi R'\|_\infty\le 2s^2k^{-105}$.

[CorrectionProblem.circle](../../PlasmaLean/Design/CircularStepBounds.lean) reduces convergence to the following task. Choose a solution at every stage with $\|v\|_\infty,|b|\le k^{-52}$ and periodic $C^{258}$ functions $v,Lv$ whose derivatives of order 258 have norm at most $k^{276}$. The normalized solution proves solvability alone. A bound for arbitrary solutions would fail because of the free angular constant. The proof uses a specific choice of Fourier solutions through the normal multiplier, the two means and the angular equation.

### Uniform bounds and closure of the iteration

[Jet](../../PlasmaLean/Design/CircularJetBounds.lean) records periodicity, $C^n$ regularity and the bounds
$$\|\partial^j f\|_\infty\le A d^{\max(j-l,0)},\qquad 0\le j\le n.$$
Here $d$ is either 1 or the stage size $k$. The reserve $l$ counts derivatives that cost no factor of $d$. [Multiplication](../../PlasmaLean/Design/CircularJetAlgebra.lean) preserves the reserve since the exponents in each Leibniz term sum to at most $\max(j-l,0)$. [Composition](../../PlasmaLean/Design/CircularJetComposition.lean) preserves it by differentiating once and inducting on the reserve. For [the derivative of the perturbation along the graph](../../PlasmaLean/Design/CircularColumnJet.lean), the chain rule at order $j>0$ uses the scale $2k^{\max(j-9,0)/j}$. This retains nine derivatives through order 267, with constant $267!\,2^{267}$ times the perturbation size.

[The Fourier inverse](../../PlasmaLean/Design/CircularTameSolver.lean) selects one solution whose derivative of every order $j$, including zero, is bounded by a fixed multiple of the forcing derivative of order $j+3$ when available. [The gauge](../../PlasmaLean/Design/CircularUniformGauge.lean) spends three of the nine reserved derivatives. Thus the gauge, its shifted inverse and the transformed shear have uniform bounds through order six and controlled growth through order 264. The graph and perturbation sizes are chosen small enough to control the inverse and shear near $1$ and $\tau$ respectively.

[The two mean equations](../../PlasmaLean/Design/CircularBoundedMeans.lean) have determinant of magnitude at least $|\tau|/4$, also when the normal multiplier equals one. [The angular mean](../../PlasmaLean/Design/CircularAngularMean.lean) vanishes exactly. For forcing bounded by $A d^j$, the [same reduced solution](../../PlasmaLean/Design/CircularJetReduced.lean) costs at most a constant times $A d^{j+3}$ in the normal component and $A d^{j+6}$ in the angular component, provided the input derivatives exist. Constants are independent of $s$ and $k$.

The [frame estimate](../../PlasmaLean/Design/CircularFrameSizes.lean) applies these bounds with $d=1$ and forcing of order $k^{-53}$, then $d=k$ and forcing bounded by a constant times $k^{j+3}$. [Reconstruction](../../PlasmaLean/Design/CircularVectorSizes.lean) gives the required $k^{-52}$ size and $k^{276}$ derivative bounds for large $k$. This proves [correction_problem and circle_theorem](../../PlasmaLean/Design/CircularCircleTheorem.lean) for every nonzero twist. [Magnetic intersection](../../PlasmaLean/Design/CircularExactRotation.lean) kills the constant translation while preserving the parametrization and rotation law. [Polar injectivity](../../PlasmaLean/Design/CircularPolarEmbedding.lean) gives a simple closed section curve.

### A complementary finite-turn estimate with two-sided bounds

[Flow.MagneticTwist.finite_turns](../../PlasmaLean/Design/CircularFiniteTurns.lean) applies to the full-turn flows of the same selected polynomial. Write $r=\|z\|$ in the launch plane and $H$ for the quadratic energy in the polynomial chart. There are constants $l,L_*>0$ such that for every $K,\epsilon>0$, all sufficiently small launches satisfy

$$|H(R^n z)-H(z)|\le\epsilon r^2,\qquad
lr\le\|u(R^n z,t)\|\le L_* r$$

whenever $nr^2\le K$ and $0\le t\le 2\pi$. Each arc starts at its section value, solves the angular field-line equation and retains positive cylindrical radius and density. The [iteration estimate](../../PlasmaLean/Theory/Circular/SlowDrift.lean) uses the one-step $o(r^4)$ drift and quadratic comparison to keep the iterates in the local chart. [Two-sided arc bounds](../../PlasmaLean/Design/CircularArcBounds.lean) control excursions between returns.

The admissible launch radius depends on $K$ and $\epsilon$. The theorem gives no numerical radius, physical time in seconds or confinement bound for drifting particles.

## Prescribing the change in the actual action

[Construction.prescribe_change and Flow.quadratic_change](../../PlasmaLean/Design/CircularQuadratic.lean) give a common pair of angles $θ,s$. For any fitting harmonic seed $p$ and any quadratic form $D$, a finite correction gives a harmonic field $q$ with the same axis. Let $u$ denote a direction in the physical frame at $s$ and let $v$ be its [transport to angle zero](../../PlasmaLean/Theory/Circular/Launch.lean). This linear correspondence is bijective. For each fixed $u$ the exact one-pass actions satisfy

$$\lim_{e\to0} \frac{A_q(ev)-A_p(ev)}{e^2}=D(u).$$

The same pair of fields works in all directions. The two actions are stationary and use the same mirror threshold. The normalized change is the coefficient in an expansion in powers of $e$. Under twice differentiability the corresponding Hessian difference on the direction is twice this coefficient.

The proof has four steps.

1. The [assembled Cauchy data](../../PlasmaLean/Design/CircularAssembled.lean) determine two radial components of the field Hessian. [Differentiating divergence and curl](../../PlasmaLean/Design/CircularTensor.lean) recovers every quadratic transverse component. The degree-four and degree-five potential corrections contribute zero here.
2. A [uniform Taylor estimate](../../PlasmaLean/Theory/Circular/QuadraticLimit.lean) along the old trajectory gives the leading Cartesian change. At fixed positions this term is transverse, so its [direct effect](../../PlasmaLean/Design/CircularDirect.lean) on field strength and arclength vanishes at this order.
3. The [forced difference theorem](../../PlasmaLean/Theory/Circular/ForcedDifference.lean) identifies the normalized displacement of the two nonlinear solutions. The [moving derivative estimate](../../PlasmaLean/Theory/Circular/MovingDerivative.lean) transfers it to strength and arclength.
4. [Profiles.compare](../../PlasmaLean/Theory/Circular/ActionComparison.lean) integrates the normalized difference. It separates the compact interior, the two shrinking mirror intervals and the forbidden exterior. The [adjoint pairing](../../PlasmaLean/Design/CircularForced.lean) gives precisely the finite control form.

This is a relative result. A negative change need not make the corrected action decrease away from the axis if the seed action increases faster. The absolute expansion and the argument with varying directions above address this issue. The magnetic difference is now measured on the actual return. The bounce twist equation remains a model constraint.

## Nonlinear trajectories and the mirror integral

[Construction.selected_stationary](../../PlasmaLean/Design/CircularAction.lean) keeps the order of selection above. For the same polynomial and angle it supplies one nonlinear flow on $[-π,π]$ and proves that every directional derivative of the one-pass action vanishes at the axis. The integration interval really is the unique accessible well on this window for all sufficiently small launches along each fixed direction.

The proof extends the integral to the full window by taking the square root of a negative argument to be zero. For an unperturbed gap $b≠0$ and perturbed gap $a$, the absolute difference of the clipped square roots is at most $|a-b|/√{|b|}$. The two singularities in the bound are integrable because the unperturbed mirrors are simple. This proves the first derivative without assuming the factorization in the earlier moving-endpoint theorem. Differentiating that bound again would introduce a nonintegrable singularity.

## Comparing two nearby trajectories

[SecondFlow.uniform and quotient](../../PlasmaLean/Theory/Circular/SecondFlow.lean) compare two trajectories launched at the same point. At any order $j$, a uniform residual of order $o(|e|^j)$ along the trial displacement $e^j R$ gives a uniform error of that order in the actual difference. The assembled field now satisfies this comparison at order two.

[GapBound](../../PlasmaLean/Theory/Circular/GapBound.lean) bounds the absolute reference gap below by $C|t-a|$ close to a moving mirror $a$. On a radius $δ$ interval containing $a$, [ShiftedRoot](../../PlasmaLean/Theory/Circular/ShiftedRoot.lean) bounds the integral of the inverse square root of distance to $a$ by $4√δ$. If the two arclength densities and gaps differ by at most $η$, and the reference length density and comparison square root are bounded by $M$, [Clipped.mirror_tail](../../PlasmaLean/Theory/Circular/MirrorTail.lean) bounds the integral of the absolute difference of action densities by

$$Mη(2δ+4√δ/√C).$$

Thus for $η$ bounded by a constant times $|e|^j$, the normalized collar contribution can be made arbitrarily small. This estimate does not require coincident mirrors.

## Proof map

| Statement | Lean evidence | Remaining boundary |
|---|---|---|
| Cauchy data have a unique finite harmonic extension | [Harmonic.harmonic and unique](../../PlasmaLean/Theory/Circular/Harmonic.lean), [FourierJet.harmonic_fourier](../../PlasmaLean/Theory/Circular/FourierJet.lean) | Algebraic existence does not control coefficient size. |
| The Fourier seed and corrections give the specified field | [Seed.seed](../../PlasmaLean/Theory/Circular/Seed.lean), [PolynomialField.vacuum](../../PlasmaLean/Theory/Circular/PolynomialField.lean), [Construction.field_and_seed](../../PlasmaLean/Design/CircularConstruction.lean) | The polynomial target need not decay at infinity. |
| Actual axial strength, Hessian and linearized field-line velocity | [Axis.axis_field, orbit, dRR, dRZ, dZR, dZZ](../../PlasmaLean/Design/CircularAxis.lean), [Axis.velocity_deriv](../../PlasmaLean/Design/CircularVelocity.lean), [Linear.physical and aperiodic](../../PlasmaLean/Theory/Circular/Linear.lean) | No invariant magnetic torus follows from linear nonresonance alone. |
| Integral cancellation, with simple turning points | [Rotation.positive_near_floor and negative_near_peak](../../PlasmaLean/Theory/Circular/Rotation.lean), [Rotation.exists_low_frequency_zero](../../PlasmaLean/Theory/Circular/Continuity.lean) | Independent of the numerical bracket. No uniqueness or explicit width. |
| First derivative of the moving-endpoint action | [Variation.Factored.variation](../../PlasmaLean/Theory/Circular/Variation.lean), [Axis.cylindrical_variations](../../PlasmaLean/Design/CircularStrength.lean), [Construction.stationary](../../PlasmaLean/Design/CircularTarget.lean) | Requires a differentiable family with the proved linear displacement, interior regularity and the stated square-root factorization. This conditional formula remains useful for other families. |
| Nonlinear flow and first variation | [Construction.flow_exists](../../PlasmaLean/Design/CircularFlow.lean), [Flow.isolated](../../PlasmaLean/Design/CircularIsolation.lean) | The launch neighborhood may shrink with the number of turns. |
| Actual one-pass action, simple mirrors and cancellation | [Flow.mirrors and action_deriv](../../PlasmaLean/Design/CircularAction.lean), [Clipped.action_deriv](../../PlasmaLean/Theory/Circular/Clipped.lean) | Stationarity alone does not imply a maximum. |
| Finite controls, with no distributional pulse in the output | [Control.pulse, quadratic_onto and fourth_onto](../../PlasmaLean/Theory/Circular/Control.lean), [Control.nearby](../../PlasmaLean/Theory/Circular/Transport.lean), [Control.select_programs](../../PlasmaLean/Theory/Circular/Selection.lean) | Only the quadratic correction has been identified with the corresponding action change. |
| A control is realized by its intended Cauchy coefficients | [Control.addition_jets and fourth_jets](../../PlasmaLean/Theory/Circular/Program.lean), [Control.quadratic_eq and quartic_eq](../../PlasmaLean/Theory/Circular/Response.lean) | Cauchy data fix the harmonic polynomial. The complete higher transverse Taylor comparison remains open. |
| The cubic program actually drives the stated linear equation | [Rotation.adjoint_pos](../../PlasmaLean/Theory/Circular/Adjoint.lean), [Rotation.driven_adjoint](../../PlasmaLean/Theory/Circular/Fubini.lean), [Control.quadratic_realized](../../PlasmaLean/Theory/Circular/Pairing.lean) | The driven solution starts at zero displacement. It measures the difference between two flows. The absolute term uses the separate seed expansion above. |
| Fourth angular moment and the twist test from the review | [Control.moment_frame and magnetic_moment](../../PlasmaLean/Theory/Circular/Moment.lean), [Twist.exists_twist_band](../../PlasmaLean/Theory/Circular/Twist.lean) | The area formula with a twice continuously differentiable remainder must still be derived from a geometric normal form. |

The proof of exact finite control uses the envelopes $(1+\cos(t-s))^n$. After normalization their averages converge to the point response on a proper arc. A finite-dimensional subspace is closed, so the point response is in the span of **finite** integral responses. The program datatype then extracts a finite expression using addition and scaling. Two nonconformally related frames supply all quadratic directions. The same second frame has nonzero complex fourth moment. The proof of the zero uses a regularizing substitution, endpoint sign estimates and the intermediate value theorem. No external quadrature oracle occurs in either argument.

## Finite time, invariant curves and coils

[Pulse.returns](../../PlasmaLean/Theory/Circular/Pulse.lean) gives a shorter route to a finite-time result. For a return displacement $h$, suppose a linear observable increment $p$ annihilates the leading drift $Y$. Assume $\|p\|\le D$, $\|h\|\le V\epsilon$, $\|h-\epsilon Y\|\le K\epsilon^2$ and observable Taylor error at most $L\|h\|^2$. Up to the first possible exit, the change per return is at most $(LV^2+DK)\epsilon^2$. With a guarded image chart, the starting action gap must exceed $N$ times this bound. The proof includes the step that might cross the boundary. The 7000-step sanity example is explicit Euler rotation in the plane with outward drift. It is not a stellarator test.

[Bounce.scaled_island and all_times](../../PlasmaLean/Theory/Circular/Bounce.lean) separately show how a supplied invariant set for an iterate, comparison error and between-return estimates imply trapping. They do not construct the invariant set. Neither a high-derivative iteration estimate nor Moser's invariant-curve theorem is invoked as an axiom.

[Coil.roundLayer and layer_spacing](../../PlasmaLean/Design/CircularMeridians.lean) give actual closed meridians and separation between different radii. [Coil.filament_bound](../../PlasmaLean/Theory/Circular/Filaments.lean) controls the field error for the project's Biot–Savart integral with a supplied sheet fit and geometric bounds. [Coil.finite_tolerance](../../PlasmaLean/Theory/Circular/Coil.lean) is an abstract uniform midpoint estimate. Its rate is first order in inverse filament count. The round test layers alone do not generate the nonaxisymmetric target. Existence of suitable winding currents, accuracy in derivative norms, return-map persistence and practical current and gap constraints remain open.

## Reproduction and next proof obligations

With dependencies installed, build the 1402 roots individually and run the targeted audit.

```sh
lake build PlasmaLean.Design.CircularConfinedConstruction
lake build PlasmaLean.Design.CircularPressureTrace
lake build PlasmaLean.Design.CircularCoreObstruction
lake build PlasmaLean.Design.CircularPressureLaw
lake build PlasmaLean.Design.CircularPressureAE
lake build PlasmaLean.Design.CircularAngularResponse
lake build PlasmaLean.Design.CircularUniformPressure
lake build PlasmaLean.Design.CircularPressureChart
lake build PlasmaLean.Design.CircularPressureRegularity
lake build PlasmaLean.Design.CircularAnchorDensity
lake build PlasmaLean.Design.CircularPathPressure
lake build PlasmaLean.Design.CircularCornerGraphs
lake build PlasmaLean.Design.CircularPressureQuadratic
lake build PlasmaLean.Design.CircularPressureDifferential
lake build PlasmaLean.Design.CircularSteadyHeat
lake build PlasmaLean.Design.CircularEdgeFloor
lake build PlasmaLean.Design.CircularEdgeRatio
lake build PlasmaLean.Design.CircularScaledLosses
lake build PlasmaLean.Design.CircularWinding
lake build PlasmaLean.Design.CircularPassage
lake build PlasmaLean.Design.CircularRenewal
lake build PlasmaLean.Design.CircularAmbipolar
lake build PlasmaLean.Design.CircularAlphaCurrent
lake build PlasmaLean.Design.CircularLinearEnergy
lake build PlasmaLean.Design.CircularMaxwellian
lake build PlasmaLean.Design.CircularCellContact
lake build PlasmaLean.Design.CircularFraction
lake build PlasmaLean.Design.CircularRegularFraction
lake build PlasmaLean.Design.CircularNestedExit
lake build PlasmaLean.Design.CircularCoilPassage
lake build PlasmaLean.Design.CircularCoilFilaments
lake build PlasmaLean.Design.CircularMeridianNested
lake build PlasmaLean.Design.CircularWirePressure
lake build PlasmaLean.Design.CircularWireRound
lake build PlasmaLean.Design.CircularBundlePressure
lake build PlasmaLean.Design.CircularCartesianPressure
lake build PlasmaLean.Design.CircularStackPressure
lake build PlasmaLean.Design.CircularGapSelection
lake build PlasmaLean.Design.CircularDropSelection
lake build PlasmaLean.Design.CircularBridgeSelection
lake build PlasmaLean.Design.CircularTiltSelection
lake build PlasmaLean.Design.CircularNewtonVariation
lake build PlasmaLean.Design.CircularNewtonCenter
lake build PlasmaLean.Design.CircularNewtonSelection
lake build PlasmaLean.Design.CircularModeCohomology
lake build PlasmaLean.Design.CircularTransportNext
lake build PlasmaLean.Design.CircularLiftSelection
lake build PlasmaLean.Design.CircularPrepareExistence
lake build PlasmaLean.Design.CircularPowerSelection
lake build PlasmaLean.Design.CircularMetricSelection
lake build PlasmaLean.Design.CircularSlitSelection
lake build PlasmaLean.Design.CircularGermConstruction
lake build PlasmaLean.Design.CircularRigidConstruction
lake build PlasmaLean.Design.CircularPicardConstruction
lake build PlasmaLean.Design.CircularCircleReduction
lake build PlasmaLean.Design.CircularGraphGerm
lake build PlasmaLean.Design.CircularDensityGerm
lake build PlasmaLean.Design.CircularExactGerm
lake build PlasmaLean.Design.CircularRotationScaled
lake build PlasmaLean.Design.CircularCorrectionTrace
lake build PlasmaLean.Design.CircularFrameReference
lake build PlasmaLean.Design.CircularIterationReduction
lake build PlasmaLean.Design.CircularShearReduction
lake build PlasmaLean.Design.CircularTubeReduction
lake build PlasmaLean.Design.CircularSmoothConstruction
lake build PlasmaLean.Design.CircularCauchyConstruction
lake build PlasmaLean.Design.CircularCollarConstruction
lake build PlasmaLean.Design.CircularStressConstruction
lake build PlasmaLean.Design.CircularWindingConstruction
lake build PlasmaLean.Design.CircularCurrentConstruction
lake build PlasmaLean.Design.CircularCoincidentConstruction
lake build PlasmaLean.Design.CircularUniformWinding
lake build PlasmaLean.Design.CircularScaledConstruction
lake build PlasmaLean.Design.CircularAngleConstruction
lake build PlasmaLean.Design.CircularPersistConstruction
lake build PlasmaLean.Design.CircularPersistTwisting
lake build PlasmaLean.Design.CircularPersistAnnulus
lake build PlasmaLean.Design.CircularPersistDynamics
lake build PlasmaLean.Design.CircularPersistExact
lake build PlasmaLean.Design.CircularPersistComplex
lake build PlasmaLean.Design.CircularPersistIntersection
lake build PlasmaLean.Design.CircularSixStep
lake build PlasmaLean.Design.CircularSixConstruction
lake build PlasmaLean.Design.CircularSixOrdered
lake build PlasmaLean.Design.CircularSweepConstruction
lake build PlasmaLean.Design.CircularSweepConserved
lake build PlasmaLean.Design.CircularSweepConstructionOuter
lake build PlasmaLean.Design.CircularShellConstruction
lake build PlasmaLean.Design.CircularShellTrialConstruction
lake build PlasmaLean.Design.CircularShellBalanceConstruction
lake build PlasmaLean.Design.CircularSixDependenceConstruction
lake build PlasmaLean.Design.CircularJumpConstruction
lake build PlasmaLean.Design.CircularBadConstruction
lake build PlasmaLean.Design.CircularBadEndpoints
lake build PlasmaLean.Design.CircularBadAlignment
lake build PlasmaLean.Design.CircularJumpStackAngle
lake build PlasmaLean.Design.CircularJumpAngleConstruction
lake build PlasmaLean.Design.CircularJumpEndpoints
lake build PlasmaLean.Design.CircularWallTests
lake build PlasmaLean.Design.CircularWallEnergy
lake build PlasmaLean.Design.CircularWallCylinder
lake build PlasmaLean.Design.CircularWallFrameExtension
lake build PlasmaLean.Design.CircularWallCriterion
lake build PlasmaLean.Design.CircularWallClockTest
lake build PlasmaLean.Design.CircularWallClockEnergy
lake build PlasmaLean.Design.CircularWallThinEnergy
lake build PlasmaLean.Design.CircularWallDensityEnergy
lake build PlasmaLean.Design.CircularWallPairingEnergy
lake build PlasmaLean.Design.CircularWallCurvedEndpoints
lake build PlasmaLean.Design.CircularWallMotionEnergy
lake build PlasmaLean.Design.CircularWallPathEnergy
lake build PlasmaLean.Design.CircularWallFrozen
lake build PlasmaLean.Design.CircularWallVacuumPair
lake build PlasmaLean.Design.CircularWallSweepRadius
lake build PlasmaLean.Design.CircularWallGraphPair
lake build PlasmaLean.Design.CircularWallOrientedEndpoints
lake build PlasmaLean.Design.CircularWallDomainComparison
lake build PlasmaLean.Design.CircularWallGraphComparison
lake build PlasmaLean.Design.CircularWallTranslations
lake build PlasmaLean.Design.CircularWallTranslatedStep
lake build PlasmaLean.Design.CircularWallSolve
lake build PlasmaLean.Design.CircularWallUnique
lake build PlasmaLean.Design.CircularWallInvariant
lake build PlasmaLean.Design.CircularWallAccumulation
lake build PlasmaLean.Design.CircularWallAnalyticAccumulation
lake build PlasmaLean.Design.CircularWallWeightedAccumulation
lake build PlasmaLean.Design.CircularWallBarrierEndpoints
lake build PlasmaLean.Design.CircularWallShellEndpoints
lake build PlasmaLean.Design.CircularWallGraphShellEndpoints
lake build PlasmaLean.Design.CircularWallCoveredShellEndpoints
lake build PlasmaLean.Design.CircularWallClearance
lake build PlasmaLean.Design.CircularWallReferenceShellEndpoints
lake build PlasmaLean.Design.CircularWallMovedShellEndpoints
lake build PlasmaLean.Design.CircularWallTwoCutPair
lake build PlasmaLean.Design.CircularWallMappedShellEndpoints
lake build PlasmaLean.Design.CircularWallTrialShellEndpoints
lake build PlasmaLean.Design.CircularWallHodgeShellEndpoints
lake build PlasmaLean.Design.CircularWallMinimumShellEndpoints
lake build PlasmaLean.Design.CircularWallCutMoments
lake build PlasmaLean.Design.CircularWallCutEquivalence
lake build PlasmaLean.Design.CircularWallMinimumBulkLimit
lake build PlasmaLean.Design.CircularWallPathShellEndpoints
lake build PlasmaLean.Design.CircularWallBulkShellEndpoints
lake build PlasmaLean.Design.CircularWallEnergyShellEndpoints
lake build PlasmaLean.Design.CircularWallCompatibleShellEndpoints
lake build PlasmaLean.Design.CircularWallPhysicalCoercivity
lake build PlasmaLean.Design.CircularWallFluxShellEndpoints
lake build PlasmaLean.Design.CircularWallSampleShellEndpoints
lake build PlasmaLean.Design.CircularWallDirectionShellEndpoints
lake build PlasmaLean.Design.CircularWallOuterShellEndpoints
lake build PlasmaLean.Design.CircularWallInnerControl
lake build PlasmaLean.Design.CircularWallCoerciveShellEndpoints
lake build PlasmaLean.Design.CircularMovingCritical
lake build PlasmaLean.Design.CircularGapPencilMatch
lake build PlasmaLean.Design.CircularMovingMatch
lake build PlasmaLean.Design.CircularMovingTarget
lake build PlasmaLean.Design.CircularMovingMetricMatch
lake build PlasmaLean.Design.CircularMovingStack
lake build PlasmaLean.Design.CircularMovingDrop
lake build PlasmaLean.Design.CircularMovingLarge
lake build PlasmaLean.Design.CircularMovingActual
lake build PlasmaLean.Design.CircularMovingPinned
lake build PlasmaLean.Design.CircularMovingTuned
lake build PlasmaLean.Design.CircularMovingCompare
lake build PlasmaLean.Design.CircularMovingUniformReturn
lake build PlasmaLean.Design.CircularMovingPeriodicData
lake build PlasmaLean.Design.CircularMovingPeriodicReturn
lake build PlasmaLean.Design.CircularMovingFullTube
lake build PlasmaLean.Design.CircularMovingComparisonReturn
lake build PlasmaLean.Design.CircularMovingHalfSpace
lake build PlasmaLean.Design.CircularMovingAlgebraTrace
lake build PlasmaLean.Design.CircularMovingRealReturn
lake build PlasmaLean.Design.CircularMovingControlledReturn
lake build PlasmaLean.Design.CircularMovingBoundedSweep
lake build PlasmaLean.Design.CircularMovingPinnedControl
lake build PlasmaLean.Design.CircularMovingCenterControl
lake build PlasmaLean.Design.CircularMovingCancellation
lake build PlasmaLean.Design.CircularMovingCoercive
lake build PlasmaLean.Design.CircularMovingCommonField
lake build PlasmaLean.Design.CircularMovingTermination
lake build PlasmaLean.Design.CircularMovingDipoleStack
lake build PlasmaLean.Design.CircularMovingObservation
lake build PlasmaLean.Design.CircularMovingAnnularPressure
lake build PlasmaLean.Design.CircularMovingExteriorPressure
lake build PlasmaLean.Design.CircularMovingLayerPressure
lake build PlasmaLean.Design.CircularMovingPotential
lake build PlasmaLean.Design.CircularMovingNeumannPressure
lake build PlasmaLean.Design.CircularMovingKernelPressure
lake build PlasmaLean.Design.CircularMovingChartPressure
lake build PlasmaLean.Design.CircularMovingVacuumPressure
lake build PlasmaLean.Design.CircularMovingSheetExterior
lake build PlasmaLean.Design.CircularMovingStackIncident
lake build PlasmaLean.Design.CircularMovingShapePressure
lake build PlasmaLean.Design.CircularMovingWeakVariation
lake build PlasmaLean.Design.CircularMovingWeakPressure
lake build PlasmaLean.Design.CircularMovingTracePressure
lake build PlasmaLean.Design.CircularMovingBaseJumpStack
lake build PlasmaLean.Design.CircularMovingTraceEquilibrium
lake build PlasmaLean.Design.CircularMovingMultiplierSolve
lake build PlasmaLean.Design.CircularMovingEstimatedEquilibrium
lake build PlasmaLean.Design.CircularMovingControlPressure
lake build PlasmaLean.Design.CircularMovingPairedEquilibrium
lake build PlasmaLean.Design.CircularMovingEnergyShift
lake build PlasmaLean.Design.CircularMovingVariationalEquilibrium
lake build PlasmaLean.Design.CircularMovingCompactEquilibrium
lake build PlasmaLean.Design.CircularMovingGalerkinEquilibrium
lake build PlasmaLean.Design.CircularMovingDerivativeEquilibrium
lake build PlasmaLean.Design.CircularMovingFrequencyReal
lake build PlasmaLean.Design.CircularMovingOperatorDecay
lake build PlasmaLean.Design.CircularMovingAngularBound
lake build PlasmaLean.Design.CircularMovingDualCoercivity
lake build PlasmaLean.Design.CircularMovingFlatCollar
lake build PlasmaLean.Design.CircularMovingFrameLift
lake build PlasmaLean.Design.CircularMovingPolynomialCoercivity
lake build PlasmaLean.Design.CircularMovingRealTrials
lake build PlasmaLean.Design.CircularMovingSpectralTrials
lake build PlasmaLean.Design.CircularMovingPairTrials
lake build PlasmaLean.Design.CircularMovingSpectralEquilibrium
lake build PlasmaLean.Design.CircularMovingCartesianEquilibrium
lake build PlasmaLean.Design.CircularMovingPolynomialUpper
lake build PlasmaLean.Design.CircularMovingMixedEnergy
lake build PlasmaLean.Design.CircularMovingOrbitEquilibrium
lake build PlasmaLean.Design.CircularMovingSmoothLoads
lake build PlasmaLean.Design.CircularMovingPhysicalEquilibrium
lake build PlasmaLean.Design.CircularMovingPressurePath
lake build PlasmaLean.Design.CircularMovingMaterialEquilibrium
lake build PlasmaLean.Design.CircularMovingGraphDomains
lake build PlasmaLean.Design.CircularMovingGraphWeakResponse
lake build PlasmaLean.Design.CircularMovingGraphRegularityData
lake build PlasmaLean.Design.CircularMovingGraphStack
lake build PlasmaLean.Design.CircularMovingGraphRepresentative
lake build PlasmaLean.Design.CircularMovingGraphWeakShape
lake build PlasmaLean.Design.CircularMovingGraphWeakHarmonic
lake build PlasmaLean.Design.CircularMovingGraphMixedShape
lake build PlasmaLean.Design.CircularMovingGraphClassicalFields
lake build PlasmaLean.Design.CircularMovingGraphHarmonicShape
lake build PlasmaLean.Design.CircularMovingRegularEquilibrium
lake build PlasmaLean.Design.CircularMovingGraphCurrents
lake build PlasmaLean.Design.CircularMovingGraphPiola
lake build PlasmaLean.Design.CircularMovingGraphOrientation
lake build PlasmaLean.Design.CircularMovingGraphStackFlux
lake build PlasmaLean.Design.CircularMovingGraphStackVacuum
lake build PlasmaLean.Design.CircularMovingSmoothLiftDomains
lake build PlasmaLean.Design.CircularMovingGraphMovedCurrent
lake build PlasmaLean.Design.CircularMovingGraphLocalRecover
lake build PlasmaLean.Design.CircularMovingGraphStackRecovery
lake build PlasmaLean.Design.CircularMovingGraphStackClassical
lake build PlasmaLean.Design.CircularMovingGraphLocalGraphs
lake build PlasmaLean.Design.CircularMovingGraphFarField
lake build PlasmaLean.Design.CircularMovingGraphRealizedGraphs
lake build PlasmaLean.Design.CircularMovingGraphContinued
lake build PlasmaLean.Design.CircularMovingGraphIncident
lake build PlasmaLean.Design.CircularMovingGraphSharpIncident
lake build PlasmaLean.Design.CircularMovingGraphVectorTraces
lake build PlasmaLean.Design.CircularMovingGraphNormalized
lake build PlasmaLean.Design.CircularMovingGraphAction
lake build PlasmaLean.Design.CircularMovingOrbitActiveLoad
lake build PlasmaLean.Design.CircularMovingOrbitAlgebra
lake build PlasmaLean.Design.CircularMovingGraphPressureComponent
lake build PlasmaLean.Design.CircularMovingOrbitTraceObservation
lake build PlasmaLean.Design.CircularMovingOrbitMultiply
lake build PlasmaLean.Design.CircularMovingOrbitGenerator
lake build PlasmaLean.Design.CircularMovingOrbitDomain
lake build PlasmaLean.Design.CircularMovingOrbitTraceStack
lake build PlasmaLean.Design.CircularMovingOrbitSolve
lake build PlasmaLean.Design.CircularMovingOrbitRecovery
lake build PlasmaLean.Design.CircularMovingOrbitCorrection
lake build PlasmaLean.Design.CircularMovingGraphExteriorHarmonic
lake build PlasmaLean.Design.CircularMovingOrbitCollar
lake build PlasmaLean.Design.CircularMovingGraphSegmentCorrection
lake build PlasmaLean.Design.CircularMovingOrbitProfile
lake build PlasmaLean.Design.CircularMovingOrbitJacobian
lake build PlasmaLean.Design.CircularMovingOrbitDescent
lake build PlasmaLean.Design.CircularMovingGraphCascadeSides
lake build PlasmaLean.Design.CircularMovingConeProduct
lake build PlasmaLean.Design.CircularMovingConeVector
lake build PlasmaLean.Design.CircularMovingConeBound
lake build PlasmaLean.Design.CircularMovingSmoothLiftPair
lake build PlasmaLean.Design.CircularMovingOrbitShiftRate
lake build PlasmaLean.Design.CircularMovingSmoothLiftBundle
lake build PlasmaLean.Design.CircularMovingOrbitDifferenceBound
lake build PlasmaLean.Design.CircularMovingSmoothLiftBand
lake build PlasmaLean.Design.CircularMovingSmoothLiftSquare
lake build PlasmaLean.Design.CircularMovingOrbitDifference
lake build PlasmaLean.Design.CircularMovingTangentialSquare
lake build PlasmaLean.Design.CircularMovingSmoothLiftDifference
lake build PlasmaLean.Design.CircularMovingTangentialStack
lake build PlasmaLean.Design.CircularMovingGraphNormalStack
lake build PlasmaLean.Design.CircularMovingGraphNormalGraph
lake build PlasmaLean.Design.CircularMovingPulledShape
lake build PlasmaLean.Design.CircularMovingAtomTrace
lake build PlasmaLean.Design.CircularMovingShiftMetric
lake build PlasmaLean.Design.CircularMovingShiftFrame
lake build PlasmaLean.Design.CircularMovingWeakCrossUniform
lake build PlasmaLean.Design.CircularMovingShiftDomains
lake build PlasmaLean.Design.CircularCutBound
lake build PlasmaLean.Design.CircularFiniteTurns
lake build PlasmaLean.Design.CircularBarrier
lake build PlasmaLean.Design.CircularIsolation
lake build PlasmaLean.Design.CircularMeridians
lake build PlasmaLean.Theory.Circular.Pulse
lake build PlasmaLean.Theory.Circular.Twist
lake build PlasmaLean.Design.CircularMovingGraphActiveResponse
lake build PlasmaLean.Design.CircularMovingInteriorJets
lake build PlasmaLean.Design.CircularMovingGraphSmoothIncident
lake build PlasmaLean.Design.CircularMovingOrbitModelJacobian
lake build PlasmaLean.Design.CircularMovingOrbitDeterminant
lake build PlasmaLean.Design.CircularMovingGraphFixedIncident
lake build PlasmaLean.Design.CircularMovingGraphReferenceSupport
lake build PlasmaLean.Design.CircularMovingGraphShiftResponse
lake build PlasmaLean.Design.CircularMovingGraphActiveWindows
lake build PlasmaLean.Design.CircularMovingOrbitModelMetric
lake build PlasmaLean.Design.CircularMovingGraphMaterialPressure
lake build PlasmaLean.Design.CircularMovingGraphRealizedMaterial
lake build PlasmaLean.Design.CircularMovingOrbitTraceRay
lake build PlasmaLean.Design.CircularMovingGraphIncidentPressure
lake build PlasmaLean.Design.CircularMovingGraphRayMotion
lake build PlasmaLean.Design.CircularMovingGraphFaceVacuum
lake build PlasmaLean.Design.CircularMovingGraphJointControl
lake build PlasmaLean.Design.CircularMovingGraphExteriorSum
lake build PlasmaLean.Design.CircularMovingGraphShellPeriod
lake build PlasmaLean.Design.CircularMovingGraphShellScale
lake build PlasmaLean.Design.CircularMovingGraphWeakOperator
lake build PlasmaLean.Design.CircularMovingOrbitResponseOperator
lake build PlasmaLean.Design.CircularMovingGraphExteriorOperator
lake build PlasmaLean.Design.CircularMovingGraphActiveOperator
lake build PlasmaLean.Design.CircularMovingGraphExteriorObservation
lake build PlasmaLean.Design.CircularMovingGraphTraceOperator
lake build PlasmaLean.Design.CircularMovingGraphMeasurementOperator
lake build PlasmaLean.Design.CircularMovingGraphTangentOperator
lake build PlasmaLean.Design.CircularMovingGraphRebuildOperator
lake build PlasmaLean.Design.CircularMovingGraphIncidentFamily
lake build PlasmaLean.Design.CircularMovingGraphExteriorIncrement
lake build PlasmaLean.Design.CircularMovingGraphIncidentRealization
lake build PlasmaLean.Design.CircularMovingGraphExteriorCurrent
lake build PlasmaLean.Design.CircularMovingGraphExteriorNoFlux
lake build PlasmaLean.Design.CircularMovingGraphExteriorRecovery
lake build PlasmaLean.Design.CircularMovingGraphIncidentBounds
lake build PlasmaLean.Design.CircularMovingGraphPointwiseIncident
lake build PlasmaLean.Design.CircularMovingGraphJointPressure
lake build PlasmaLean.Design.CircularMovingGraphIncidentLoad
lake build PlasmaLean.Design.CircularMovingGraphShellControl
lake build PlasmaLean.Design.CircularMovingGraphIncidentNeumannOperator
lake build PlasmaLean.Design.CircularMovingGraphShellDirection
lake build PlasmaLean.Design.CircularMovingGraphIncidentHarmonic
lake build PlasmaLean.Design.CircularMovingGraphIncidentEvaluation
lake build PlasmaLean.Design.CircularMovingGraphIncidentGreen
lake build PlasmaLean.Design.CircularMovingGraphIncidentRegular
lake build PlasmaLean.Design.CircularMovingGraphIncidentClassical
lake build PlasmaLean.Design.CircularMovingGraphIndicatorPower
lake build PlasmaLean.Design.CircularMovingGraphNormalOrder
lake build PlasmaLean.Design.CircularMovingGraphRecoverGreenOrder
lake build PlasmaLean.Design.CircularMovingGraphJetOrder
lake build PlasmaLean.Design.CircularMovingGraphJetPower
lake build PlasmaLean.Design.CircularMovingGraphPoissonOrder
lake build PlasmaLean.Design.CircularMovingGraphLoopPressure
lake build PlasmaLean.Design.CircularMovingGraphIncidentBackground
lake build PlasmaLean.Design.CircularMovingGraphLoopVacuum
lake build PlasmaLean.Design.CircularMovingGraphVacuumLimit
lake build PlasmaLean.Design.CircularMovingGraphStackCoils
lake build PlasmaLean.Design.CircularMovingGraphRegularEquilibrium
lake build PlasmaLean.Design.CircularMovingGraphLoopDirections
lake build PlasmaLean.Design.CircularMovingGraphReferenceStack
lake build PlasmaLean.Design.CircularMovingGraphReferenceUnscale
lake build PlasmaLean.Design.CircularMovingGraphReferenceExistence
lake build PlasmaLean.Design.CircularMovingGraphReferenceCoils
lake build PlasmaLean.Design.CircularMovingGraphReferenceExterior
lake build PlasmaLean.Design.CircularMovingGraphCoilExistence
lake build PlasmaLean.Design.CircularMovingGraphNearTraces
lake build PlasmaLean.Design.CircularMovingGraphCurrentPersistence
lake build PlasmaLean.Design.CircularMovingGraphNonzeroCurrent
lake build PlasmaLean.Design.CircularMovingGraphCurrentExterior
lake build PlasmaLean.Design.CircularMovingGraphCompactMotion
lake build PlasmaLean.Design.CircularMovingGraphCoreRepresentation
lake build PlasmaLean.Design.CircularMovingGraphCoreKernel
lake build PlasmaLean.Design.CircularMovingGraphVacuumInterior
lake build PlasmaLean.Design.CircularMovingGraphInteriorTwist
lake build PlasmaLean.Design.CircularMovingGraphCoilDynamics
lake build PlasmaLean.Design.CircularMovingGraphCoreAccuracy
lake build PlasmaLean.Design.CircularMovingGraphCoreClose
lake build PlasmaLean.Design.CircularMovingGraphCoreJets
lake build PlasmaLean.Design.CircularMovingGraphInteriorSeeds
lake build PlasmaLean.Design.CircularMovingGraphInteriorDynamics
lake build PlasmaLean.Design.CircularMovingGraphCoilHits
lake build PlasmaLean.Design.CircularMovingGraphCoreFlow
lake build PlasmaLean.Design.CircularMovingGraphDiskReturn
lake build PlasmaLean.Design.CircularMovingGraphInteriorAction
lake build PlasmaLean.Design.CircularMovingGraphInteriorDisk
lake build PlasmaLean.Design.CircularMovingGraphInteriorHits
lake build PlasmaLean.Design.CircularMovingGraphInteriorIntersection
lake build PlasmaLean.Design.CircularMovingGraphInteriorLaunch
lake build PlasmaLean.Design.CircularMovingGraphCoilStrength
lake build PlasmaLean.Design.CircularMovingGraphCoreStrength
lake build PlasmaLean.Design.CircularMovingGraphInteriorLift
lake build PlasmaLean.Design.CircularMovingGraphInteriorCone
lake build PlasmaLean.Design.CircularMovingGraphInteriorHit
lake build PlasmaLean.Design.CircularMovingGraphInteriorDisks
lake build PlasmaLean.Design.CircularMovingGraphCoilTori
lake build PlasmaLean.Design.CircularMovingGraphInteriorTori
lake build PlasmaLean.Design.CircularMovingGraphInteriorKAM
lake build PlasmaLean.Design.CircularMovingGraphInteriorReal
lake build PlasmaLean.Design.CircularMovingGraphInteriorPatch
lake build PlasmaLean.Design.CircularMovingGraphInteriorStep
lake build PlasmaLean.Design.CircularMovingGraphInteriorTrial
lake build PlasmaLean.Design.CircularMovingGraphInteriorThree
lake build PlasmaLean.Design.CircularMovingGraphInteriorSuspend
lake build PlasmaLean.Design.CircularMovingGraphInteriorExtract
lake build PlasmaLean.Design.CircularMovingGraphInteriorExact
lake build PlasmaLean.Design.CircularMovingGraphInteriorSolve
lake build PlasmaLean.Design.CircularMovingGraphCoilTransform
lake build PlasmaLean.Design.CircularMovingGraphInteriorPhysical
lake build PlasmaLean.Design.CircularMovingGraphInteriorContract
lake build PlasmaLean.Design.CircularMovingGraphInteriorCurrent
lake build PlasmaLean.Design.CircularMovingGraphInteriorDot
lake build PlasmaLean.Design.CircularMovingGraphInteriorNest
lake build PlasmaLean.Design.CircularMovingGraphInteriorNested
lake build PlasmaLean.Design.CircularMovingGraphInteriorPath
lake build PlasmaLean.Design.CircularMovingGraphInteriorPolar
lake build PlasmaLean.Design.CircularMovingGraphInteriorRadial
lake build PlasmaLean.Design.CircularMovingGraphInteriorTrack
lake build PlasmaLean.Design.CircularMovingGraphInteriorWind
lake build PlasmaLean.Design.CircularMovingGraphCoilPulse
lake build PlasmaLean.Design.CircularMovingGraphPulseScale
lake build PlasmaLean.Design.CircularMovingGraphPulseTime
lake build PlasmaLean.Design.CircularMovingGraphPulsePair
lake build PlasmaLean.Design.CircularMovingGraphInteriorConfinement
lake build PlasmaLean.Design.CircularMovingGraphLocalEnergy
lake build PlasmaLean.Design.CircularMovingGraphLocalWork
lake build PlasmaLean.Design.CircularMovingGraphBulkStability
lake build PlasmaLean.Design.CircularMovingGraphCoilSpatial
lake build PlasmaLean.Design.CircularMovingGraphPulseSpace
lake build PlasmaLean.Design.CircularMovingGraphPulseDilation
lake build PlasmaLean.Design.CircularMovingGraphPulseDilationExit
lake build PlasmaLean.Design.CircularMovingGraphPulseMount
lake build PlasmaLean.Design.CircularMovingGraphPulseCurrent
lake build PlasmaLean.Design.CircularMovingGraphPulseMounts
lake build PlasmaLean.Design.CircularMovingGraphPulseFamily
lake build PlasmaLean.Design.CircularMovingGraphPulseTransform
lake build PlasmaLean.Design.CircularMovingGraphPulseQuadratic
lake build PlasmaLean.Design.CircularMovingGraphPulseSpatial
lake build PlasmaLean.Design.CircularMovingGraphIdealProjection
lake build PlasmaLean.Design.CircularMovingGraphIdealDisplacement
lake build PlasmaLean.Design.CircularMovingGraphCoilScattering
lake build PlasmaLean.Design.CircularMovingGraphFlightBound
lake build PlasmaLean.Design.CircularMovingGraphFlightCompact
lake build PlasmaLean.Design.CircularMovingGraphFlightCutoff
lake build PlasmaLean.Design.CircularMovingGraphFlightExist
lake build PlasmaLean.Design.CircularMovingGraphFlightOpposite
lake build PlasmaLean.Design.CircularMovingGraphFlightRisk
lake build PlasmaLean.Design.CircularMovingGraphFlightWeight
lake build PlasmaLean.Design.CircularMovingGraphFlightWindow
lake build PlasmaLean.Design.CircularMovingGraphCoilInventory
lake build PlasmaLean.Design.CircularMovingGraphCoilThermal
lake build PlasmaLean.Design.CircularMovingGraphBallLayer
lake build PlasmaLean.Design.CircularMovingGraphCoilProtected
lake build PlasmaLean.Design.CircularMovingGraphWeakContinuity
lake build PlasmaLean.Design.CircularMovingGraphIdealTrace
lake build PlasmaLean.Design.CircularMovingGraphCoilTransverse
lake build PlasmaLean.Design.CircularMovingGraphKickEnergy
lake build PlasmaLean.Design.CircularMovingGraphAverageThermal
lake build PlasmaLean.Design.CircularMovingGraphCoilHigh
lake build PlasmaLean.Design.CircularMovingGraphCoilIdealHigh
lake build PlasmaLean.Design.CircularMovingGraphCoilResponse
lake build PlasmaLean.Design.CircularMovingGraphCoilReduction
lake build PlasmaLean.Design.CircularMovingGraphCoilGrowth
lake build PlasmaLean.Design.CircularMovingGraphCoilGalerkin
lake build PlasmaLean.Design.CircularMovingGraphSkewEvolution
lake build PlasmaLean.Design.CircularMovingGraphCoilWeak
lake build PlasmaLean.Design.CircularMovingGraphCoilCommon
lake build PlasmaLean.Design.CircularMovingGraphBathControl
lake build PlasmaLean.Design.CircularMovingGraphOUKickDual
lake build PlasmaLean.Design.CircularMovingGraphModalStep
lake build PlasmaLean.Design.CircularMovingGraphFlightStep
lake build PlasmaLean.Design.CircularMovingGraphGroundedFlight
lake build PlasmaLean.Design.CircularMovingGraphAngularSphere
lake build PlasmaLean.Design.CircularMovingGraphExitChartFlux
lake build PlasmaLean.Design.CircularMovingGraphTagLedger
lake build PlasmaLean.Design.CircularMovingGraphTorusWallExists
lake build PlasmaLean.Design.CircularMovingGraphCoilWallExists
lake build PlasmaLean.Design.CircularMovingGraphCellEstimateCurrent
lake build PlasmaLean.Design.CircularMovingGraphEntropyStep
lake build PlasmaLean.Design.CircularMovingGraphCoilMesh
lake build PlasmaLean.Design.CircularMovingGraphCellFluxEnergy
lake build PlasmaLean.Design.CircularMovingGraphGasPitch
lake build PlasmaLean.Design.CircularMovingGraphModalWorkGram
lake build PlasmaLean.Design.CircularMovingGraphGasLaunchCoil
lake build PlasmaLean.Design.CircularMovingGraphGasFloorLimit
lake build PlasmaLean.Design.CircularMovingGraphBurnPerformance
lake build PlasmaLean.Design.CircularMovingGraphReactionCompare
lake build PlasmaLean.Design.CircularMovingGraphSerreTensor
lake build PlasmaLean.Design.CircularMovingGraphTailNormIntegrated
lake build PlasmaLean.Design.CircularMovingGraphWorkHolder
lake build PlasmaLean.Design.CircularMovingGraphWorkPower
lake build PlasmaLean.Design.CircularMovingGraphWorkShort
lake build PlasmaLean.Design.CircularMovingGraphBurnGaussianMoments
lake build PlasmaLean.Design.CircularMovingGraphBurnTruncate
lake build PlasmaLean.Design.CircularMovingGraphBurnCalibrateSmooth
lake build PlasmaLean.Design.CircularMovingGraphBurnPanel
lake build PlasmaLean.Design.CircularMovingGraphBurnPanelLaunch
lake build PlasmaLean.Design.CircularMovingGraphBurnFuel
lake build PlasmaLean.Design.CircularMovingGraphBurnEvolution
lake build PlasmaLean.Design.CircularMovingGraphBurnBoschFactors
lake build PlasmaLean.Design.CircularMovingGraphBurnBirthLaunch
lake build PlasmaLean.Design.CircularMovingGraphBurnElectron
lake build PlasmaLean.Design.CircularMovingGraphBurnBoschSums
lake build PlasmaLean.Design.CircularMovingGraphBurnBoschNominal
lake build PlasmaLean.Design.CircularMovingGraphBurnContractPulse
lake build PlasmaLean.Design.CircularMovingGraphBurnCoil
lake build PlasmaLean.Design.CircularMovingGraphBurnSpatialLedger
lake build PlasmaLean.Design.CircularMovingGraphBurnJoint
lake build PlasmaLean.Design.CircularMovingGraphBurnBoschEvent
lake build PlasmaLean.Design.CircularMovingGraphBurnHazardLaunch
lake build PlasmaLean.Design.CircularMovingGraphBurnHazardDeposit
lake build PlasmaLean.Design.CircularMovingGraphBurnCorrelationProject
lake build PlasmaLean.Design.CircularMovingGraphBurnTaylorSphere
lake build PlasmaLean.Design.CircularMovingGraphBurnCorrelationNominal
lake build PlasmaLean.Design.CircularMovingGraphBurnRetainJoint
lake build PlasmaLean.Design.CircularMovingGraphWallPullMotion
lake build PlasmaLean.Design.CircularMovingGraphWallGap
lake build PlasmaLean.Design.CircularMovingGraphWallSelect
lake build PlasmaLean.Design.CircularMovingGraphWallFamily
lake build PlasmaLean.Design.CircularMovingGraphWallWeight
lake build PlasmaLean.Design.CircularMovingGraphWallCloseStrain
lake build PlasmaLean.Design.CircularMovingGraphWallDefect
lake build PlasmaLean.Design.CircularMovingGraphWallBeta
lake build PlasmaLean.Design.CircularMovingGraphWallEvolutionFamily
lake build PlasmaLean.Design.CircularMovingGraphWallSide
lake build PlasmaLean.Design.CircularMovingGraphWallTaylorMinimum
lake build PlasmaLean.Design.CircularMovingGraphWallJump
lake build PlasmaLean.Design.CircularMovingGraphWallEvolutionIsometry
lake build PlasmaLean.Design.CircularMovingGraphWallSlide
lake build PlasmaLean.Design.CircularMovingGraphWallSlipPath
lake build PlasmaLean.Design.CircularMovingGraphWallCommon
lake build PlasmaLean.Design.CircularMovingGraphWallVariationFamily
lake build PlasmaLean.Design.CircularMovingGraphWallScaleBurn
lake build PlasmaLean.Design.CircularMovingGraphBurnRetainSpatialFamily
lake build PlasmaLean.Design.CircularMovingGraphBurnRetainSpatialReference
lake build PlasmaLean.Design.CircularMovingGraphCutResolution
lake build PlasmaLean.Design.CircularMovingGraphPlanar
lake build PlasmaLean.Design.CircularMovingGraphCutFluxTrace
lake build PlasmaLean.Design.CircularMovingGraphCone
lake build PlasmaLean.Design.CircularMovingGraphRelEventGain
lake build PlasmaLean.Design.CircularMovingGraphRelThermalController
lake build PlasmaLean.Design.CircularMovingGraphRelWall
lake build PlasmaLean.Design.CircularMovingGraphCutProfileLimit
lake build PlasmaLean.Design.CircularMovingGraphTransverse
lake build PlasmaLean.Design.CircularMovingGraphCutInventoryTransfer
lake build PlasmaLean.Design.CircularMovingGraphCutLedgerSeal
lake build PlasmaLean.Design.CircularMovingGraphRelCollisionJacobian
lake build PlasmaLean.Design.CircularMovingGraphConePhase
lake build PlasmaLean.Design.CircularMovingGraphCutRecord
lake build PlasmaLean.Design.CircularMovingGraphCutCubeSum
lake build PlasmaLean.Design.CircularMovingGraphCutGrid
lake build PlasmaLean.Design.CircularMovingGraphCutMeasured
lake build PlasmaLean.Design.CircularMovingGraphLateralWindow
lake build PlasmaLean.Design.CircularMovingGraphRelKernelSegment
lake build PlasmaLean.Design.CircularMovingGraphCutGauss
lake build PlasmaLean.Design.CircularMovingGraphCutReadout
lake build PlasmaLean.Design.CircularMovingGraphCutWallFamily
lake build PlasmaLean.Design.CircularMovingGraphDriven
lake build PlasmaLean.Design.CircularMovingGraphRelKernelMoments
lake build PlasmaLean.Design.CircularMovingGraphCutKineticGrid
lake build PlasmaLean.Design.CircularMovingGraphRelKernelCut
lake build PlasmaLean.Design.CircularMovingGraphRelReservePower
lake build PlasmaLean.Design.CircularMovingGraphCompensated
lake build PlasmaLean.Design.CircularMovingGraphRelKernelReserve
lake build PlasmaLean.Design.CircularMovingGraphRelIsotropic
lake build PlasmaLean.Design.CircularMovingGraphRelRelax
lake build PlasmaLean.Design.CircularMovingGraphRelLedger
lake build PlasmaLean.Design.CircularMovingGraphRelSurviveBounds
lake build PlasmaLean.Design.CircularMovingGraphRelPair
lake build PlasmaLean.Design.CircularMovingGraphAngleTest
lake build PlasmaLean.Design.CircularMovingGraphRelProduct
lake build PlasmaLean.Design.CircularMovingGraphRelReference
lake build PlasmaLean.Design.CircularMovingGraphRelDevice
lake build PlasmaLean.Design.CircularMovingGraphMaxwellGroup
lake build PlasmaLean.Design.CircularMovingGraphCutSISources
lake build PlasmaLean.Design.CircularMovingGraphMaxwellGroupEnergy
lake build PlasmaLean.Design.CircularMovingGraphRelStationarySystem
lake build PlasmaLean.Design.CircularMovingGraphVelocityAverageStream
lake build PlasmaLean.Design.CircularMovingGraphVelocityAverageCompact
lake build PlasmaLean.Design.CircularMovingGraphCutSIPhase
lake build PlasmaLean.Design.CircularMovingGraphRelStationaryEnergy
lake build PlasmaLean.Design.CircularMovingGraphCutSISpatial
lake build PlasmaLean.Design.CircularMovingGraphMaxwellGroupPropagation
lake build PlasmaLean.Design.CircularMovingGraphVelocityAverageWeak
lake build PlasmaLean.Design.CircularMovingGraphRelLocalKernel
lake build PlasmaLean.Design.CircularMovingGraphRelKineticWall
lake build PlasmaLean.Design.CircularMovingGraphMaxwellGroupForcedCone
lake build PlasmaLean.Design.CircularMovingGraphMaxwellSmoothFeedback
lake build PlasmaLean.Design.CircularMovingGraphRelLocalGain
lake build PlasmaLean.Design.CircularMovingGraphVelocityAverageAlmost
lake build PlasmaLean.Design.CircularMovingGraphWaveZoneSequence
lake build PlasmaLean.Design.CircularMovingGraphMaxwellSmoothSpatial
lake build PlasmaLean.Design.CircularMovingGraphRelLocalLimitSquare
lake build PlasmaLean.Design.CircularMovingGraphVelocityAverageCurrent
lake build PlasmaLean.Design.CircularMovingGraphWaveZoneTrace
lake build PlasmaLean.Design.CircularMovingGraphMaxwellSmoothReal
lake build PlasmaLean.Design.CircularMovingGraphRelDaughterDensity
lake build PlasmaLean.Design.CircularMovingGraphRelFlightLp
lake build PlasmaLean.Design.CircularMovingGraphWaveZoneJump
lake build PlasmaLean.Design.CircularMovingGraphMaxwellSmoothSolenoidal
lake build PlasmaLean.Design.CircularMovingGraphWaveZoneBall
lake build PlasmaLean.Design.CircularMovingGraphRelDaughterInverse
lake build PlasmaLean.Design.CircularMovingGraphRelFlightCone
lake build PlasmaLean.Design.CircularMovingGraphRelJumpSpecies
lake build PlasmaLean.Design.CircularMovingGraphWaveZoneLorentz
lake build PlasmaLean.Design.CircularMovingGraphRelJumpLocal
lake build PlasmaLean.Design.CircularMovingGraphRelSpeciesCurrent
lake build PlasmaLean.Design.CircularMovingGraphRelSpeciesLimit
lake build PlasmaLean.Design.CircularMovingGraphWaveZoneResponse
lake build PlasmaLean.Design.CircularMovingGraphRelDaughterSource
lake build PlasmaLean.Design.CircularMovingGraphRelSpeciesPropagate
lake build PlasmaLean.Design.CircularMovingGraphRelMildUnique
lake build PlasmaLean.Design.CircularMovingGraphRelDaughterVariation
lake build PlasmaLean.Design.CircularMovingGraphRelJumpQuotient
lake build PlasmaLean.Design.CircularMovingGraphRelMildFeedback
lake build PlasmaLean.Design.CircularMovingGraphRelJumpPairMix
lake build PlasmaLean.Design.CircularMovingGraphRelMildGauss
lake build PlasmaLean.Design.CircularMovingGraphRelBackgroundFamily
lake build PlasmaLean.Design.CircularMovingGraphRelReactionActivation
lake build PlasmaLean.Design.CircularMovingGraphRelMildFiber
lake build PlasmaLean.Design.CircularMovingGraphRelBackgroundSmooth
lake build PlasmaLean.Design.CircularMovingGraphRelBackgroundScaled
lake build PlasmaLean.Design.CircularMovingGraphRelMildReaction
lake build PlasmaLean.Design.CircularMovingGraphRelTransferIntrinsic
lake build PlasmaLean.Design.CircularMovingGraphRelReactionConservation
lake build PlasmaLean.Design.CircularMovingGraphRelMildUncontrolled
lake build PlasmaLean.Design.CircularMovingGraphRelReactionShell
lake build PlasmaLean.Design.CircularMovingGraphRelBudgetDerivative
lake build PlasmaLean.Design.CircularMovingGraphRelGateNumber
lake build PlasmaLean.Design.CircularMovingGraphRelGateControl
lake build PlasmaLean.Design.CircularMovingGraphRelGateMoment
lake build PlasmaLean.Design.CircularMovingGraphRelMildUniform
lake build PlasmaLean.Design.CircularMovingGraphRelGatePulse
lake build PlasmaLean.Design.CircularMovingGraphRelGateBudgetSpace
lake build PlasmaLean.Design.CircularMovingGraphRelProductLimitSigned
lake build PlasmaLean.Design.CircularMovingGraphRelSpectrumReal
lake build PlasmaLean.Design.CircularMovingGraphRelSpectrumPulse
lake build PlasmaLean.Design.CircularMovingGraphRelProductLimitControl
lake build PlasmaLean.Design.CircularMovingGraphRelGateReleased
lake build PlasmaLean.Design.CircularMovingGraphRelProductLimitLaw
lake build PlasmaLean.Design.CircularMovingGraphMaxwellSmoothStrong
lake build PlasmaLean.Design.CircularMovingGraphRelCapLocalObserve
lake build PlasmaLean.Design.CircularMovingGraphRelSpectrumBall
lake build PlasmaLean.Design.CircularMovingGraphMaxwellSmoothMatch
lake build PlasmaLean.Design.CircularMovingGraphRelCapFamily
lake build PlasmaLean.Design.CircularMovingGraphRelProductLimitSpace
lake build PlasmaLean.Design.CircularMovingGraphRelSpectrumAll
lake build PlasmaLean.Design.CircularMovingGraphMaxwellSmoothRestrict
lake build PlasmaLean.Design.CircularMovingGraphRelSpectrumStopped
lake build PlasmaLean.Design.CircularMovingGraphRelProductLimitLoss
lake build PlasmaLean.Design.CircularMovingGraphMaxwellSmoothError
lake build PlasmaLean.Design.CircularMovingGraphRelProductLimitPulse
lake build PlasmaLean.Design.CircularMovingGraphRelCapTraceFaces
lake build PlasmaLean.Design.CircularMovingGraphMaxwellSmoothUniform
lake build PlasmaLean.Design.CircularMovingGraphRelProductLimitStopped
lake build PlasmaLean.Design.CircularMovingGraphRelProductLimitRun
lake build PlasmaLean.Design.CircularMovingGraphRelSpectrumPatchBudget
lake build PlasmaLean.Design.CircularMovingGraphRelCapTraceCases
lake build PlasmaLean.Design.CircularMovingGraphMaxwellSmoothCurrentLimit
lake build PlasmaLean.Design.CircularMovingGraphRelSpectrumWinding
lake build PlasmaLean.Design.CircularMovingGraphRelProductLimitAligned
lake build PlasmaLean.Design.CircularMovingGraphRelCapTraceBackground
lake build PlasmaLean.Design.CircularMovingGraphRelCapField
lake build PlasmaLean.Design.CircularMovingGraphRelProductLimitSource
lake build PlasmaLean.Design.CircularMovingGraphRelCapStopDilated
lake build PlasmaLean.Design.CircularMovingGraphRelProductLimitCollision
lake build PlasmaLean.Design.CircularMovingGraphRelConeWave
lake build PlasmaLean.Design.CircularMovingGraphRelCapTransportBackground
lake build PlasmaLean.Design.CircularMovingGraphRelProductLimitKineticLocal
lake build PlasmaLean.Design.CircularMovingGraphRelCapTransportIncident
lake build PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffDual
lake build PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffScale
lake build PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffPolar
lake build PlasmaLean.Design.CircularMovingGraphRelProductLimitFieldOverlap
lake build PlasmaLean.Design.CircularMovingGraphRelCapDynamicsBlowup
lake build PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffBound
lake build PlasmaLean.Design.CircularMovingGraphRelCapGlobalRaw
lake build PlasmaLean.Design.CircularMovingGraphRelCapGlobalFixed
lake build PlasmaLean.Design.CircularMovingGraphRelRetardedSplit
lake build PlasmaLean.Design.CircularMovingGraphMaxwellCosineMagnetic
lake build PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffPulse
lake build PlasmaLean.Design.CircularMovingGraphRelRetardedSphereBound
lake build PlasmaLean.Design.CircularMovingGraphRelRetardedBalance
lake build PlasmaLean.Design.CircularMovingGraphMaxwellCosineLaunch
lake build PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffScalar
lake build PlasmaLean.Design.CircularMovingGraphRelRetardedCaps
lake build PlasmaLean.Design.CircularMovingGraphRelRetardedLifetime
lake build PlasmaLean.Design.CircularMovingGraphRelRetardedStripInitial
lake build PlasmaLean.Design.CircularMovingGraphRelRetardedCoil
lake build PlasmaLean.Design.CircularMovingGraphRelRetardedCubic
lake build PlasmaLean.Design.CircularMovingGraphPlanarWindow
lake build PlasmaLean.Design.CircularMovingGraphRelRetardedTraceUniform
lake build PlasmaLean.Design.CircularMovingGraphRelRetardedCoilEnergy
lake build PlasmaLean.Design.CircularMovingGraphPlanarFieldEnergy
lake build PlasmaLean.Design.CircularMovingGraphRelRetardedTraceBalance
lake build PlasmaLean.Design.CircularMovingGraphRelColumnMomentum
lake build PlasmaLean.Design.CircularMovingGraphRelColumnSlab
lake build PlasmaLean.Design.CircularMovingGraphPlanarRaw
lake build PlasmaLean.Design.CircularMovingGraphPlanarProbe
lake build PlasmaLean.Design.CircularMovingGraphRelRetardedTraceKato
lake build PlasmaLean.Design.CircularMovingGraphRelRetardedTraceSquare
lake build PlasmaLean.Design.CircularMovingGraphRelColumnBand
lake build PlasmaLean.Design.CircularMovingGraphRelColumnDAlembert
lake build PlasmaLean.Design.CircularMovingGraphRelColumnTrace
lake build PlasmaLean.Design.CircularMovingGraphPlanarAllFields
lake build PlasmaLean.Design.CircularMovingGraphRelColumnReference
lake build PlasmaLean.Design.CircularMovingGraphRelRetardedTraceCone
lake build PlasmaLean.Design.CircularMovingGraphRelColumnMomentDerivative
lake build PlasmaLean.Design.CircularMovingGraphRelColumnCostCurrent
lake build PlasmaLean.Design.CircularMovingGraphRelColumnCancel
lake build PlasmaLean.Design.CircularMovingGraphRelColumnMix
lake build PlasmaLean.Design.CircularMovingGraphRelRetardedTraceUniformCone
lake build PlasmaLean.Design.CircularMovingGraphRelColumnIdentify
lake build PlasmaLean.Design.CircularMovingGraphRelColumnControl
lake build PlasmaLean.Design.CircularMovingGraphRelColumnPath
lake build PlasmaLean.Design.CircularMovingGraphRelColumnDescentStopped
lake build PlasmaLean.Design.CircularMovingGraphRelColumnFreeSquare
lake build PlasmaLean.Design.CircularMovingGraphRelColumnWeak
lake build PlasmaLean.Design.CircularMovingGraphRelColumnStopped
lake build PlasmaLean.Design.CircularMovingGraphRelColumnLimit
lake build PlasmaLean.Design.CircularMovingGraphRelColumnLift
lake build PlasmaLean.Design.CircularMovingGraphRelColumnContinue
lake build PlasmaLean.Design.CircularMovingGraphRelColumnProjectTestLine
lake build PlasmaLean.Design.CircularMovingGraphRelColumnProjectTestExterior
lake build PlasmaLean.Design.CircularMovingGraphRelColumnKineticTested
lake build PlasmaLean.Design.CircularMovingGraphRelColumnProjectTestContinue
lake build PlasmaLean.Design.CircularMovingGraphRelColumnExtract
lake build PlasmaLean.Design.CircularMovingGraphRelColumnProductLaw
lake build PlasmaLean.Design.CircularMovingGraphRelColumnPreparePair
lake build PlasmaLean.Design.CircularMovingGraphRelColumnPrepareWall
lake build PlasmaLean.Design.CircularMovingGraphRelColumnExtractSupport
lake build PlasmaLean.Design.CircularMovingGraphRelColumnRealize
lake build PlasmaLean.Design.CircularMovingGraphRelColumnEndpointCube
lake build PlasmaLean.Design.CircularMovingGraphRelColumnDeviationStrip
lake build PlasmaLean.Design.CircularMovingGraphRelExteriorWeighted
lake build PlasmaLean.Design.CircularMovingGraphRelColumnRaysCurrent
lake build PlasmaLean.Design.CircularMovingGraphRelColumnUntouchedSide
lake build PlasmaLean.Design.CircularMovingGraphRelColumnThermalPaths
lake build PlasmaLean.Design.CircularMovingGraphRelColumnDaughters
lake build PlasmaLean.Design.CircularMovingGraphRelColumnFusionLaw
lake build PlasmaLean.Design.CircularMovingGraphRelColumnInventoryProbe
lake build PlasmaLean.Design.CircularMovingGraphRelColumnInterfaces
lake build PlasmaLean.Design.CircularMovingGraphRelColumnLaunchCommonStop
lake build PlasmaLean.Design.CircularMovingGraphRelColumnEntropyYoung
lake build PlasmaLean.Design.CircularMovingGraphRelColumnRotationSmooth
lake build PlasmaLean.Design.CircularMovingGraphRelColumnTimeMoment
lake build PlasmaLean.Design.CircularMovingGraphRelColumnRotationBound
lake build PlasmaLean.Design.CircularMovingGraphRelColumnWeightIntegral
lake build PlasmaLean.Design.CircularMovingGraphRelColumnAdjointSupport
lake build PlasmaLean.Design.CircularMovingGraphRelColumnAverageTrace
lake build PlasmaLean.Design.CircularMovingGraphRelColumnTimeChain
lake build PlasmaLean.Design.CircularMovingGraphRelColumnTimeChainTest
lake build PlasmaLean.Design.CircularMovingGraphRelColumnAverageRotate
lake build PlasmaLean.Design.CircularMovingGraphRelColumnDivergence
lake build PlasmaLean.Design.CircularMovingGraphRelColumnAngularMean
lake build PlasmaLean.Design.CircularMovingGraphRelColumnAdjointFieldLaw
lake build PlasmaLean.Design.CircularMovingGraphRelColumnTranslateDrift
lake build PlasmaLean.Design.CircularMovingGraphRelColumnConvectionTrace
lake build PlasmaLean.Design.CircularMovingGraphRelColumnRotationPartsDrift
lake build PlasmaLean.Design.CircularMovingGraphRelColumnSquareParts
lake build PlasmaLean.Design.CircularMovingGraphRelColumnTranslateAngular
lake build PlasmaLean.Design.CircularMovingGraphRelColumnFrontRealized
lake build PlasmaLean.Design.CircularMovingGraphRelColumnFrontEstimate
lake build PlasmaLean.Design.CircularMovingGraphRelColumnIntegratedLaw
lake build PlasmaLean.Design.CircularMovingGraphRelColumnHarmonicSquare
lake build PlasmaLean.Design.CircularMovingGraphRelColumnHarmonicDrift
lake build PlasmaLean.Design.CircularMovingGraphRelColumnPairedKernel
lake build PlasmaLean.Design.CircularMovingGraphRelColumnTranslateBound
lake build PlasmaLean.Design.CircularMovingGraphRelColumnEnergyFinal
lake build PlasmaLean.Design.CircularMovingGraphRelColumnPairedLawActual
lake build PlasmaLean.Design.CircularMovingGraphRelColumnKatoFront
lake build PlasmaLean.Design.CircularMovingGraphRelColumnPairedUpper
lake build PlasmaLean.Design.CircularMovingGraphRelColumnKatoLaw
lake build PlasmaLean.Design.CircularMovingGraphRelColumnPairedRecover
lake build PlasmaLean.Design.CircularMovingGraphRelColumnKatoInventoryInterfaces
lake build PlasmaLean.Design.CircularMovingGraphRelColumnStripInterfaces
lake build PlasmaLean.Design.CircularMovingGraphRelColumnVariationTime
lake build PlasmaLean.Design.CircularMovingGraphRelColumnVariationUnweighted
lake build PlasmaLean.Design.CircularMovingGraphRelColumnPairedZero
lake build PlasmaLean.Design.CircularMovingGraphRelColumnPairedStart
lake build PlasmaLean.Design.CircularMovingGraphRelColumnMultiplierIssued
lake build PlasmaLean.Design.CircularMovingGraphRelColumnReactionActual
lake build PlasmaLean.Design.CircularMovingGraphRelColumnChain
lake build PlasmaLean.Design.CircularMovingGraphRelColumnRimJoint
lake build PlasmaLean.Design.CircularMovingGraphRelColumnWindow
lake build PlasmaLean.Design.CircularMovingGraphRelColumnMultiplierMajor
lake build PlasmaLean.Design.CircularMovingGraphRelColumnGainActual
lake build PlasmaLean.Design.CircularMovingGraphRelColumnCombineTranslations
lake build PlasmaLean.Design.CircularMovingGraphRelColumnChainGradient
lake build PlasmaLean.Design.CircularMovingGraphRelColumnMultiplierTime
lake build PlasmaLean.Design.CircularMovingGraphRelColumnGainTime
lake build PlasmaLean.Design.CircularMovingGraphRelColumnReactionCompare
lake build PlasmaLean.Design.CircularMovingGraphRelColumnMultiplierInterfaces
lake build PlasmaLean.Design.CircularMovingGraphRelColumnSpinBound
lake build PlasmaLean.Design.CircularMovingGraphRelColumnWedgeLimitSequence
lake build PlasmaLean.Design.CircularMovingGraphRelColumnWeakSpin
lake build PlasmaLean.Design.CircularMovingGraphRelRetardedCompareLimit
lake build PlasmaLean.Design.CircularMovingGraphConeGradientLaw
lake build PlasmaLean.Design.CircularMovingGraphRelColumnCausalProfile
lake build PlasmaLean.Design.CircularMovingGraphRelColumnWeakSpinEquation
lake build PlasmaLean.Design.CircularMovingGraphRelColumnCausalApproximation
lake build PlasmaLean.Design.CircularMovingGraphRelColumnWedgeRemoveGradient
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancySample
lake build PlasmaLean.Design.CircularMovingGraphRelColumnSheetCellsCompare
lake build PlasmaLean.Design.CircularMovingGraphRelColumnSheetCompact
lake build PlasmaLean.Design.CircularMovingGraphRelColumnWedgeRemove
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyPatch
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyComparison
lake build PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketCone
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRun
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyReactionSample
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyGradient
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyStrong
lake build PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketSpherical
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRotateStage
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyLaunch
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyFirst
lake build PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketInput
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyFieldRun
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExterior
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorCost
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyAbsolute
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorBalance
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorCurrent
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorKernel
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedVertex
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedSky
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyTubePrefix
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorPulse
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedBill
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyMaxwell
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyWave
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyIdentify
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorGap
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyPlaneMaxwellLine
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyTwoProbes
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorCover
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedCropped
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyPlaneMaxwellSolution
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyMaxwellPair
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorBlowup
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorActual
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorRealized
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedMaskedData
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorAcross
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedAgreement
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyLabKinetic
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyUniformTrace
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyActualMaxwellEvolution
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancySheetAcross
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyCommonInput
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyActualMaxwellSolution
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyUniformPrefix
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyFlatCases
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancySheetBulk
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyFlatTrace
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyUniformFlatHigh
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyUniformSheetHigh
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancySheetObserve
lake build PlasmaLean.Design.CircularMovingGraphRelDiscrepancyHighScan
lake build PlasmaLean.Design.CircularMovingGraphRelRetardedTailWork
lake build PlasmaLean.Design.CircularMovingGraphRelRetardedTailAngular
lake build PlasmaLean.Design.CircularMovingGraphRelRetardedTailPass
lake build PlasmaLean.Design.CircularMovingGraphRelRetardedCompleteCubic
lake build PlasmaLean.Design.CircularMovingGraphRelEveryTrace
lake build PlasmaLean.Design.CircularMovingGraphRelOperationMeter
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialEquation
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialSlot
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialMeasured
lake build PlasmaLean.Design.CircularMovingGraphRelOperationScale
lake build PlasmaLean.Design.CircularMovingGraphRelOperationUniform
lake build PlasmaLean.Design.CircularMovingGraphRelEveryGaussRun
lake build PlasmaLean.Design.CircularMovingGraphRelOperationComplete
lake build PlasmaLean.Design.CircularMovingGraphRelOperationMicroscopic
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialOperating
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialQuantified
lake build PlasmaLean.Design.CircularMovingGraphRelEveryEnergyRegular
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialCanonicalWall
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialBudget
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialCanonicalSynchronized
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialDynamic
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialBeta
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialPeriod
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialCoreBalance
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialWallExample
lake build PlasmaLean.Design.CircularMovingGraphRelHeatUniform
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialTenSeconds
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialObstruction
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialDiagnostics
lake build PlasmaLean.Design.CircularMovingGraphRelPerturbNear
lake build PlasmaLean.Design.CircularMovingGraphRelPerturbLimit
lake build PlasmaLean.Design.CircularMovingGraphRelPerturbPhysics
lake build PlasmaLean.Design.CircularMovingGraphRelPerturbPressure
lake build PlasmaLean.Design.CircularMovingGraphRelPerturbNonzero
lake build PlasmaLean.Design.CircularMovingGraphRelPerturbCommon
lake build PlasmaLean.Design.CircularMovingGraphRelPerturbCollar
lake build PlasmaLean.Design.CircularMovingGraphRelPerturbCounts
lake build PlasmaLean.Design.CircularMovingGraphRelPerturbInitial
lake build PlasmaLean.Design.CircularMovingGraphRelPerturbAmplitude
lake build PlasmaLean.Design.CircularMovingGraphRelPerturbDevice
lake build PlasmaLean.Design.CircularMovingGraphRelStressObstruction
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialConductionDevice
lake build PlasmaLean.Design.CircularMovingGraphRelPerturbMeasured
lake build PlasmaLean.Design.CircularMovingGraphRelPerturbScenarios
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialConductionRelative
lake build PlasmaLean.Design.CircularMovingGraphRelStressObstructionEdge
lake build PlasmaLean.Design.CircularMovingGraphRelPerturbDiagnostics
lake build PlasmaLean.Design.CircularMovingGraphRelPopulationUniform
lake build PlasmaLean.Design.CircularMovingGraphRelStressObstructionAe
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialNetScenarios
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialConductionFraction
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialConductionScenarios
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossScenarios
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagnetic
lake build PlasmaLean.Design.CircularMovingGraphRelGyroObstruction
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTinyDevice
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagneticEnergy
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagneticRMS
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagneticFamily
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossFamily
lake build PlasmaLean.Design.CircularMovingGraphRelGyroScenarios
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossRoundScenarios
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagneticRequirement
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTinyLabels
lake build PlasmaLean.Design.CircularMovingGraphRelPhotonEmpty
lake build PlasmaLean.Design.CircularMovingGraphRelPhotonDark
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossRoundExposure
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarPeriods
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagneticJoint
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagneticEnvelope
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarLaunch
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarColumn
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossConeRecord
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialPhotonCostPrefix
lake build PlasmaLean.Design.CircularMovingGraphRelGreyScenarios
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarExcess
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityDevice
lake build PlasmaLean.Design.CircularMovingGraphRelFluxHistory
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockMonotone
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityRegional
lake build PlasmaLean.Design.CircularMovingGraphRelStripHistory
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarCut
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockRound
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityAveraged
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarDrive
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockDuration
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSelected
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarAveraged
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityResolved
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityYield
lake build PlasmaLean.Design.CircularMovingGraphRelOnsetScenarios
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityFusing
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarMeridian
lake build PlasmaLean.Design.CircularMovingGraphRelStockEvents
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityRobust
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossCurrentRecord
lake build PlasmaLean.Design.CircularMovingGraphRelCrossScenarios
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityObstruction
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarProbeLimit
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossCurrentAlive
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityRecord
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarMeterPair
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityMetered
lake build PlasmaLean.Design.CircularMovingGraphRelToroidalScenarios
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossActionRecord
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarDevice
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossActionSuperposition
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityControlled
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossMarksRecord
lake build PlasmaLean.Design.CircularMovingGraphRelWindowScenarios
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityRadial
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityTube
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarColumnPair
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossWindowsResolved
lake build PlasmaLean.Design.CircularMovingGraphRelPolarCover
lake build PlasmaLean.Design.CircularMovingGraphRelPolarCoils
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarTubePair
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySurveyed
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossWindowsSequence
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarWeakLimit
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarWeakForm
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarWeakDevice
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySignalsSI
lake build PlasmaLean.Design.CircularMovingGraphRelAxialCentered
lake build PlasmaLean.Design.CircularMovingGraphRelAxialSurvey
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityAdaptive
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinInterior
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPreassigned
lake build PlasmaLean.Design.CircularMovingGraphRelPlaneCommon
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinRecord
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorSupport
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityEscape
lake build PlasmaLean.Design.CircularMovingGraphRelSectionThreshold
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorRealize
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinPaired
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityCentral
lake build PlasmaLean.Design.CircularMovingGraphRelTemporalDevice
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorFlat
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinSampled
lake build PlasmaLean.Design.CircularMovingGraphRelSurveyCommon
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupTransfer
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorRaw
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeDepth
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupKinetic
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorMeridian
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupDriven
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeMicroscopic
lake build PlasmaLean.Design.CircularMovingGraphRelTangentColumn
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeSimultaneous
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupInterior
lake build PlasmaLean.Design.CircularMovingGraphRelTangentFluxAction
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupStrong
lake build PlasmaLean.Design.CircularMovingGraphRelColumnarLocal
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupUniversal
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupAllSweeps
lake build PlasmaLean.Design.CircularMovingGraphRelTangentFluxExpanding
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeRegularPaths
lake build PlasmaLean.Design.CircularMovingGraphRelMeridianSharpAbsolute
lake build PlasmaLean.Design.CircularMovingGraphRelMeridionalClosing
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupAllSurveys
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCadlagHistories
lake build PlasmaLean.Design.CircularMovingGraphRelMeridianSharpScenarios
lake build PlasmaLean.Design.CircularMovingGraphRelBandsDevice
lake build PlasmaLean.Design.CircularMovingGraphRelMeridianSharpLocal
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakColumn
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeGeneratorExpected
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakSensor
lake build PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatBound
lake build PlasmaLean.Design.CircularMovingGraphRelSnapshotsUniform
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakMomentum
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingStep
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingSlab
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakSharp
lake build PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatLaunch
lake build PlasmaLean.Design.CircularMovingGraphRelPeaksReduction
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingSources
lake build PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatRuns
lake build PlasmaLean.Design.CircularMovingGraphRelResolutionsDevice
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakIntegrated
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingRecord
lake build PlasmaLean.Design.CircularMovingGraphRelSimultaneousDevice
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakResolved
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingIndexed
lake build PlasmaLean.Design.CircularMovingGraphRelUnifiedExistence
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingClockExact
lake build PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatTraceInterior
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakExtract
lake build PlasmaLean.Design.CircularMovingGraphRelAnnuliWave
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakMeters
lake build PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatTraceDevices
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridRecord
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakDevice
lake build PlasmaLean.Design.CircularMovingGraphRelAnnuliUniversal
lake build PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatTraceDerivative
lake build PlasmaLean.Design.CircularMovingGraphRelUnifiedPoint
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakUniversal
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakUnique
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakFirstColumn
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakPressure
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakFamily
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridDevice
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakExistence
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteIntegral
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteLift
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteAdvection
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteCoercive
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteAdmissible
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteDevice
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakUnified
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakAccuracy
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridPath
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakMatched
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteNoExit
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEuler
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteHarmonic
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEulerTotal
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridRealMart
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteBudget
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakNonnegative
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridProcessRecord
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakChargedFamily
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEndpoint
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingPathRecord
lake build PlasmaLean.Design.CircularMovingGraphWallFinitePhysicalFields
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEndpointDirect
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakUniformDevice
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakBoxDevice
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteMaterial
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteGapMinimum
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteMaterialWork
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakZoneDevice
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakCommonFamily
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingPathControlRecord
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionConservation
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakApertureMeter
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionTrace
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteRelativeFlux
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingCovRecord
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionNoExit
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingSdeRecord
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionRest
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakApertureDevice
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionSpectrumExamples
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakSensorDevice
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingItoRecord
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakUncutFamily
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorLaunch
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteReducedExamples
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorEulerian
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLiftRecord
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDilationInterior
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingReconstructAngular
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDilationSustained
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDilationEulerian
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyDiffShift
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingProductRecord
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyLimit
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorConeCollar
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyMiddle
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyChain
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLevyRecord
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorMHDCollar
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyIterate
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyEnergy
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyVariation
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyUniform
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorMHDLaunch
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyExistence
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorExistence
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyFamilyUnique
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorDevice
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyFamilyTheorem
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorFamilyContinuous
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorActiveAxis
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorFamilyDevice
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointParticipants
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftWork
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftExtend
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRecord
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftJoin
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointContact
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorDriftMHD
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftSolution
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftSpeed
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftDevice
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorDriftUniform
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftUniformSolution
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftTwoBalls
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorDriftJetDevice
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftUniformPulse
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorDriftJetTheorem
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointLower
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftMagneticSolution
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleVacuum
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftFastSolution
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleJetFamily
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointAlpha
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleEnergy
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointNeutral
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleDuration
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyChart
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyCore
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorHomologyUniform
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyVolume
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyUniform
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointNeutralRecord
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyExistence
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyLimitState
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorHomologyJetClosure
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyPulses
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRounds
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyShape
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleRadialDuration
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRevealed
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyTransverse
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointTrackRecord
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyJumpSlice
lake build PlasmaLean.Design.CircularMovingGraphRelEinsteinRecord
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleComparisonDevice
lake build PlasmaLean.Design.CircularMovingGraphRelEinsteinFamily
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointConditionalRecord
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterStationary
lake build PlasmaLean.Design.CircularMovingGraphRelEinsteinDevice
lake build PlasmaLean.Design.CircularMovingGraphRelEinsteinDistinct
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterRigidity
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointHeliumRecord
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterTrace
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleComparisonMarked
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointCausal
lake build PlasmaLean.Design.CircularMovingGraphRelEinsteinLedger
lake build PlasmaLean.Design.CircularMovingGraphRelEinsteinFloor
lake build PlasmaLean.Design.CircularMovingGraphRelEinsteinRecoil
lake build PlasmaLean.Design.CircularMovingGraphRelEinsteinRange
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterCoercive
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleComparisonAnyDevice
lake build PlasmaLean.Design.CircularMovingGraphRelEinsteinSectorContrast
lake build PlasmaLean.Design.CircularMovingGraphRelEinsteinCubic
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterTransfer
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointLaunchRecord
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterAffineRigidity
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialCollarTrials
lake build PlasmaLean.Design.CircularMovingGraphRelEinsteinUniformFamily
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointTimelineRecord
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterVacuumPower
lake build PlasmaLean.Design.CircularMovingGraphRelEinsteinDipole
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxSource
lake build PlasmaLean.Design.CircularMovingGraphRelEinsteinInverseSlope
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterShapeRigidity
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterRecover
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointTimelinePhysical
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterObservedObstruction
lake build PlasmaLean.Design.CircularMovingGraphRelEinsteinInverseFamily
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxAnnular
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartRecord
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxSigned
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFollow
lake build PlasmaLean.Design.CircularMovingGraphRelEinsteinKAMWindow
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartReaction
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFloor
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointNeutralFlight
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxDevice
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchNecessary
lake build PlasmaLean.Design.CircularMovingGraphRelEinsteinAnchorMatch
lake build PlasmaLean.Design.CircularMovingGraphRelEinsteinAnchorReturn
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchRigid
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartReadingLaw
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchSmall
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchStrain
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxThin
lake build PlasmaLean.Design.CircularMovingGraphRelEinsteinAnchorWall
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartPhysical
lake build PlasmaLean.Design.CircularMovingGraphRelEinsteinAnchorBand
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartMartingale
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchPrescribe
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxAll
lake build PlasmaLean.Design.CircularMovingGraphRelEinsteinAnchorCohomSlope
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartWork
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchAll
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialDilutePerformance
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchSpinRigid
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartKnownPhase
lake build PlasmaLean.Design.CircularMovingGraphRelEinsteinDiluteFamily
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteEquations
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchCompatibility
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteExistence
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchThreshold
lake build PlasmaLean.Design.CircularMovingGraphRelEinsteinDiluteMaxwell
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialDilutePulses
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartShared
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchPolarized
lake build PlasmaLean.Design.CircularMovingGraphRelEinsteinDiluteLaunch
lake build PlasmaLean.Design.CircularMovingGraphRelEinsteinDiluteProtected
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchOmission
lake build PlasmaLean.Design.CircularMovingGraphRelEinsteinDiluteScan
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartMarginals
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteControl
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFunctional
lake build PlasmaLean.Design.CircularMovingGraphRelEinsteinAnchorPredictorFiber
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartPhysicalRecord
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteBalance
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFourier
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchAction
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartPhysicalExistence
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchMixedRate
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFourierLift
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteIdealLaunch
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchNormalDensity
lake build PlasmaLean.Design.CircularMovingGraphRelEinsteinAnchorPredictorDefect
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchNonzero
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteStoreSample
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartTaggedCounted
lake build PlasmaLean.Design.CircularMovingGraphRelEinsteinAnchorPredictorCovariance
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchShellTrace
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchTraceJet
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyThermal
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchJointAction
lake build PlasmaLean.Design.CircularMovingGraphWallCoilMinimum
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchJointVector
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialCommonDevice
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFiniteUnique
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFiniteMatch
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteReactionPulse
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteReactionNominal
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchWallFull
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchBulkReduce
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchBulkRealize
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteCoolingMeasured
lake build PlasmaLean.Design.CircularMovingGraphRelDiagnosticSample
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyUnion
lake build PlasmaLean.Design.CircularMovingGraphRelDiagnosticInstruments
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchAccelerationRotation
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyObserved
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyLaboratory
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchOrbitRigid
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyInventory
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchTripleBoundary
lake build PlasmaLean.Design.CircularMovingGraphMaxwellPromptEnergy
lake build PlasmaLean.Design.CircularMovingGraphRelDiagnosticDragWindows
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchSymmetrySecond
lake build PlasmaLean.Design.CircularMovingGraphRelDiagnosticDragMixture
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchPoseBoundary
lake build PlasmaLean.Design.CircularMovingGraphMaxwellPromptWinding
lake build PlasmaLean.Design.CircularMovingGraphRelDiagnosticDragPulse
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchAlignmentBoundary
lake build PlasmaLean.Design.CircularMovingGraphMaxwellPromptPulse
lake build PlasmaLean.Design.CircularMovingGraphRelDiagnosticDragAbsolute
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchAlignmentVisible
lake build PlasmaLean.Design.CircularMovingGraphMaxwellPromptVessel
lake build PlasmaLean.Design.CircularMovingGraphRelFirstFluxProjection
lake build PlasmaLean.Design.CircularMovingGraphMaxwellPromptMinimum
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticConvex
lake build PlasmaLean.Design.CircularMovingGraphRelFirstFluxDevice
lake build PlasmaLean.Design.CircularMovingGraphRelFirstFluxSweep
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticBarrier
lake build PlasmaLean.Design.CircularMovingGraphRelFirstFluxReadings
lake build PlasmaLean.Design.CircularMovingGraphRelFirstFluxMoving
lake build PlasmaLean.Design.CircularMovingGraphMaxwellPromptCross
lake build PlasmaLean.Design.CircularMovingGraphRelFirstFluxNearby
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticColumn
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticTilt
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticRegular
lake build PlasmaLean.Design.CircularMovingGraphRelDiagnosticBandHard
lake build PlasmaLean.Design.CircularMovingGraphRelFirstFluxAdditive
lake build PlasmaLean.Design.CircularMovingGraphRelDiagnosticBandGaussianComparison
lake build PlasmaLean.Design.CircularMovingGraphRelFirstFluxRadialDerivative
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticDemand
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticInterval
lake build PlasmaLean.Design.CircularMovingGraphRelFirstFluxLaunchPiece
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchGalerkinTrajectory
lake build PlasmaLean.Design.CircularMovingGraphMaxwellPromptDelayedRelease
lake build PlasmaLean.Design.CircularMovingGraphRelFirstFluxSample
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchGalerkinProjection
lake build PlasmaLean.Design.CircularMovingGraphRelFirstFluxFixedNormal
lake build PlasmaLean.Design.CircularMovingGraphRelLayerShape
lake build PlasmaLean.Design.CircularMovingGraphMaxwellPromptLinearSwitch
lake build PlasmaLean.Design.CircularMovingGraphRelMatchedTolerance
lake build PlasmaLean.Design.CircularMovingGraphRelLayerQuadrupole
lake build PlasmaLean.Design.CircularMovingGraphRelLayerPressure
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchThirdRate
lake build PlasmaLean.Design.CircularMovingGraphAxisAuditPrepare
lake build PlasmaLean.Design.CircularMovingGraphWallLinearAuditIdentify
lake build PlasmaLean.Design.CircularMovingGraphAuditFixed
lake build PlasmaLean.Design.CircularMovingGraphAxisAuditPeriod
lake build PlasmaLean.Design.CircularMovingGraphWallLinearAuditTraction
lake build PlasmaLean.Design.CircularMovingGraphAuditSigned
lake build PlasmaLean.Design.CircularMovingGraphAuditMollify
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteAuditMinimum
lake build PlasmaLean.Design.CircularMovingGraphWallLinearAuditLift
lake build PlasmaLean.Design.CircularMovingGraphAuditWork
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteAuditTransfer
lake build PlasmaLean.Design.CircularMovingGraphAuditStable
lake build PlasmaLean.Design.CircularMovingGraphAuditPrescribed
lake build PlasmaLean.Design.CircularMovingGraphWallL2Dual
lake build PlasmaLean.Design.CircularMovingGraphWallLinearAuditCommon
lake build PlasmaLean.Design.CircularMovingGraphAuditSeed
lake build PlasmaLean.Design.CircularMovingGraphWallL2Potential
lake build PlasmaLean.Design.CircularMovingGraphWallLinearAuditCriterion
lake build PlasmaLean.Design.CircularMovingGraphWallL2Piola
lake build PlasmaLean.Design.CircularMovingGraphSolidTurn
lake build PlasmaLean.Design.CircularMovingGraphSolidBoundary
lake build PlasmaLean.Design.CircularMovingGraphAuditActual
lake build PlasmaLean.Design.CircularMovingGraphWallLinearAuditRegions
lake build PlasmaLean.Design.CircularMovingGraphWallL2SmallTrace
lake build PlasmaLean.Design.CircularMovingGraphWallL2Pull
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteFreeRegion
lake build PlasmaLean.Design.CircularMovingGraphWallLinearAuditCutBound
lake build PlasmaLean.Design.CircularMovingGraphSolidFilled
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteFreeOrthogonal
lake build PlasmaLean.Design.CircularMovingGraphSolidWall
lake build PlasmaLean.Design.CircularMovingGraphSolidPair
lake build PlasmaLean.Design.CircularMovingGraphWallL2Nearby
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteFreeMagnetic
lake build PlasmaLean.Design.CircularMovingGraphWallL2Corrected
lake build PlasmaLean.Design.CircularMovingGraphSolidSpine
lake build PlasmaLean.Design.CircularMovingGraphAuditUniform
lake build PlasmaLean.Design.CircularMovingGraphWallLinearAuditMotionDerivative
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteFreeMoment
lake build PlasmaLean.Design.CircularMovingGraphWallLinearAuditDomain
lake build PlasmaLean.Design.CircularMovingGraphWallLinearStressDual
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteFreeTransfer
lake build PlasmaLean.Design.CircularMovingGraphRelMatchedUniform
lake build PlasmaLean.Design.CircularMovingGraphWallLinearStressSharp
lake build PlasmaLean.Design.CircularMovingGraphWallFiniteFreeMinimum
lake build PlasmaLean.Design.CircularMovingGraphSolidAll
lake build PlasmaLean.Design.CircularMovingGraphWallLinearStressPhysical
lake build PlasmaLean.Design.CircularMovingGraphWallLinearStressCauchy
lake build PlasmaLean.Design.CircularMovingGraphRelMatchedCorrection
lake build PlasmaLean.Design.CircularMovingGraphWallLinearStressObserved
lake build PlasmaLean.Design.CircularMovingGraphWallL2TangentNearby
lake build PlasmaLean.Design.CircularMovingGraphWallLinearStressStable
lake build PlasmaLean.Design.CircularMovingGraphWallL2AllTraces
lake build PlasmaLean.Design.CircularMovingGraphRelMatchedSpatialTotal
lake build PlasmaLean.Design.CircularMovingGraphRelWithdrawalWeight
lake build PlasmaLean.Design.CircularMovingGraphRelWithdrawalMonotone
lake build PlasmaLean.Design.CircularMovingGraphRelMatchedDevice
lake build PlasmaLean.Design.CircularMovingGraphRelWithdrawalObservation
lake build PlasmaLean.Design.CircularMovingGraphAxisAuditSlopes
lake build PlasmaLean.Design.CircularMovingGraphRelMatchedKernelRegular
lake build PlasmaLean.Design.CircularMovingGraphWallLinearStressSheets
lake build PlasmaLean.Design.CircularMovingGraphWindingLimit
lake env lean scripts/check_circular.lean
```

The Lean 4.37.0 migration rebuilt the circular dependency graph in a separate worktree with warnings as errors. The primary checkout repeated the axiom audit and compiled subsequent additions against those outputs. The 1402 roots cover 9,092 modules and 75,992 project declarations. The entire PlasmaLean library was not rebuilt.

For Q-41 the local action geometry and longitudinal bounces hold on an open energy band. The magnetic invariant-curve proof is complete for the target. The bounce area expansion, all-time particle trapping and reconstruction using winding currents are distinct remaining obligations. Until these implications are discharged the results do not certify a stable plasma island, a plasma-wide thermal fraction or engineering feasibility.
