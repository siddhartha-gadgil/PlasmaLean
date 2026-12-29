/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
import PlasmaLean.Design.CircularMovingGraphWallCoilMinimum
import PlasmaLean.Design.CircularMovingGraphRelSpatialTenSeconds
import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakSensorDevice
import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossRoundScenarios
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-!
Local article audit. The sets below count project declarations reachable
through types and values, not lines of proof or independently verified
physical assumptions. The axiom test also traverses external dependencies.
Run with `lake env lean scripts/circular/check_articles.lean` after building
the four imported modules.
-/
open Lean Elab Command
open PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

#check coil_wall_minimum
#check ten_second_device
#check ten_second_uncut_readings
#check ten_second_round_scenarios

run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let a := #[``coil_wall_minimum]
  let b := #[``ten_second_device, ``ten_second_uncut_readings, ``ten_second_round_scenarios]
  let project := fun (n : Name) => match env.getModuleIdxFor? n with
    | none => false
    | some i => (`PlasmaLean).isPrefixOf env.allImportedModuleNames[i.toNat]!
  for n in a ++ b do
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
  let overlap := left.toList.countP right.contains
  logInfo m!"Coils and ideal stability: {left.size} declarations across {lm} modules"
  logInfo m!"Ten-second pulse, readings and scenarios: {right.size} declarations across {rm} modules"
  logInfo m!"Shared declarations: {overlap}"
