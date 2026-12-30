/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
import PlasmaLean.Design.CircularMovingGraphAuditPrescribed
import PlasmaLean.Design.CircularMovingGraphAuditSeed
import PlasmaLean.Design.CircularMovingGraphSolidAll
import PlasmaLean.Design.CircularMovingGraphRelSpatialTenSeconds
import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakSensorDevice
import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossRoundScenarios
import PlasmaLean.Design.CircularMovingGraphAxisAuditSlopes
import PlasmaLean.Design.CircularMovingGraphWindingLimit
import PlasmaLean.Design.CircularMovingGraphWallLinearStressSheets
import PlasmaLean.Design.CircularMovingGraphWallFiniteEndpointTrial
import PlasmaLean.Design.CircularMovingGraphRelMatchedDevice
import PlasmaLean.Design.CircularMovingGraphRelMatchedKernelRegular
import PlasmaLean.Design.CircularMovingGraphRelWithdrawalPulse
import PlasmaLean.Design.CircularMovingGraphWallFiniteFreeSheetFix
import PlasmaLean.Design.CircularMovingGraphWallFiniteSlipMaterial
import PlasmaLean.Design.CircularMovingGraphRelMatchedRealize
import PlasmaLean.Design.CircularMovingGraphAuditHalfSurface
import PlasmaLean.Design.CircularMovingGraphAuditChoice
import PlasmaLean.Design.CircularMovingGraphAuditCircleReference
import PlasmaLean.Design.CircularMovingGraphRelMatchedDeviceRealize
import PlasmaLean.Design.CircularMovingGraphRelMatchedRayWeak
import PlasmaLean.Design.CircularMovingGraphRelSurvivorSample
import PlasmaLean.Design.CircularMovingGraphRelMatchedImbalancePair
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-!
Local article audit. The sets below count project declarations reachable
through types and values, not lines of proof or independently verified
physical assumptions. The axiom test also traverses external dependencies.
Run with `lake env lean scripts/circular/check_articles.lean` after building
the imported modules.
-/
open Lean Elab Command
open PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

#check coil_wall_prescribed
#check ten_second_device
#check ten_second_uncut_readings
#check ten_second_round_scenarios

run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let a := #[``coil_wall_prescribed, ``AxisAudit.reference_curve, ``AxisAudit.frequencies,
    ``AxisAudit.Pair.headline, ``AxisAudit.persistent, ``Solid.enclosing, ``Solid.angled,
    ``Solid.reference_pair, ``WallL2.all_traces, ``WallPath.Nonlinear.Audit.lift_free,
    ``WallLinear.Audit.intrinsic_domain, ``WallLinear.Stress.stable, ``WallLinear.Stress.sharp_time,
    ``WallLinear.Stress.cauchy, ``WallLinear.Stress.time_tensors, ``WallLinear.Stress.sheets,
    ``AxisAudit.oriented_persistent, ``AxisAudit.CenteredPair.slopes, ``Winding.thick, ``Winding.thin_limit,
    ``WallPath.Nonlinear.Endpoint.radius, ``WallPath.Nonlinear.Endpoint.Candidate.preserved,
    ``WallPath.Nonlinear.Endpoint.Candidate.mass,
    ``WallPath.Nonlinear.Audit.sheet_fix, ``WallPath.Nonlinear.Slip.cells, ``WallPath.Nonlinear.Slip.trials, ``WallPath.Nonlinear.Slip.compose,
    ``ReferenceAudit.slope, ``ReferenceAudit.zero_period, ``ReferenceAudit.choice,
    ``CircleAudit.reference, ``CircleAudit.intrinsic, ``CircleAudit.normal, ``CircleAudit.periods,
    ``HalfAudit.surface, ``HalfAudit.Lift.halfflux, ``HalfAudit.Balance.of_closed_tests]
  let b := #[``ten_second_device, ``ten_second_uncut_readings, ``ten_second_round_scenarios]
  let extra := #[``Matched.matched_device, ``Matched.Mollifier.regular, ``Matched.Mollifier.realize,
    ``Withdrawal.full_pulse, ``Withdrawal.burn_ten_seconds, ``Matched.Mollifier.prepared_device,
    ``Matched.Mollifier.Residual.Profiles.estimates, ``Matched.Ray.localized_stress,
    ``Matched.Ray.solve_open, ``Matched.Ray.balanced_of_weak]
  let project := fun (n : Name) => match env.getModuleIdxFor? n with
    | none => false
    | some i => (`PlasmaLean).isPrefixOf env.allImportedModuleNames[i.toNat]!
  for n in a ++ b ++ extra do
    let .some (.thmInfo _) := env.find? n | throwError "{n} is not a theorem"
    let axioms ← collectAxioms n
    for ax in axioms do
      unless allowed.contains ax do throwError "{n} depends on {ax}"
    logInfo m!"{n} uses {axioms}"
  let collect := fun (roots : Array Name) => do
    let mut todo := roots
    let mut visited : Std.HashSet Name := {}
    let mut modules : Std.HashSet Name := {}
    while let some n := todo.back? do
      todo := todo.pop
      if visited.contains n then continue
      let some c := env.find? n | throwError "Missing declaration {n}"
      let some i := env.getModuleIdxFor? n | throwError "Unknown source module for {n}"
      visited := visited.insert n
      modules := modules.insert env.allImportedModuleNames[i.toNat]!
      for edge in c.getUsedConstantsAsSet.toList do
        if project edge then todo := todo.push edge
    return (visited, modules.size)
  let (left, lm) ← collect a
  let (right, rm) ← collect b
  let (broad, bm) ← collect (b ++ extra)
  let overlap := left.toList.countP right.contains
  logInfo m!"Coils and ideal stability: {left.size} declarations across {lm} modules"
  logInfo m!"Ten-second pulse, readings and scenarios: {right.size} declarations across {rm} modules"
  logInfo m!"Shared declarations: {overlap}"
  logInfo m!"Pulse including additional launch and heat results: {broad.size} declarations across {bm} modules"
