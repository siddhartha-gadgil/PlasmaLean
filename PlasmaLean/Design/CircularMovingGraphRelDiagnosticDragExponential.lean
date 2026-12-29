/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticDragPowers

/-! # Elementary exponential bounds for the two drag comparisons -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace Diagnostic

open ReactionLaw PlasmaLean.Contract

namespace Drag

theorem first_upper : Real.exp 0.732 < 2.08 := by
  have e := Real.exp_bound' (x:=0.732) (by norm_num) (by norm_num) (n:=8) (by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial] at e
  linarith only [e]

theorem second_upper : Real.exp 1.362 < 3.906 := by
  have e := Real.exp_bound' (x:=0.681) (by norm_num) (by norm_num) (n:=8) (by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial] at e
  have j : Real.exp 0.681 < 1.976 := by linarith only [e]
  rw [show (1.362:ℝ) = 0.681+0.681 by norm_num,Real.exp_add,← sq]
  exact ((sq_lt_sq₀ (Real.exp_pos _).le (by norm_num)).mpr j).trans (by norm_num)

theorem first_lower : 7.57 < Real.exp 2.025 := by
  have e := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 2.025) 11
  norm_num [Finset.sum_range_succ,Nat.factorial] at e
  linarith only [e]

theorem second_lower : 27 < Real.exp 3.3 := by
  have e := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 3.3) 12
  norm_num [Finset.sum_range_succ,Nat.factorial] at e
  linarith only [e]

theorem third_lower : 27.51 < Real.exp 3.315 := by
  have e := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 3.315) 14
  norm_num [Finset.sum_range_succ,Nat.factorial] at e
  linarith only [e]

end Drag

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
