/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticDragAbsolute

/-! # Transit through a narrow helium band and a bound on fuel depletion -/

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

namespace BandPass

open Drag

theorem narrow_age {j : ℝ} (q : j ∈ Icc (300:ℝ) 700) :
    0.13 < cross j 1100 700 ∧ cross j 6100 700 < 1.10 := by
  have a := lt_of_lt_of_le (by norm_num : (0:ℝ) < 300) q.1
  constructor
  · refine lt_of_lt_of_le ?_ (cross_antitone a q.2 (by norm_num) (by norm_num))
    have b : speedCube 1100 ∈ Ioo 36482 36483 :=
      cube_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    apply lt_cross (z:=1.48) (by norm_num) (by norm_num) (by norm_num)
    · have e := Real.exp_bound' (x:=0.39) (by norm_num) (by norm_num) (n:=7) (by norm_num)
      norm_num [Finset.sum_range_succ,Nat.factorial] at e
      rw [show (0.13:ℝ)*3 = 0.39 by norm_num]
      linarith only [e]
    linarith only [cube_700.2,b.1]
  refine lt_of_le_of_lt (cross_antitone (by norm_num) q.1 (by norm_num) (by norm_num)) ?_
  have g := cross_add (by norm_num : (0:ℝ) < 300) (by norm_num : (0:ℝ) < 6100)
    (by norm_num : (0:ℝ) < 700) (by norm_num : (0:ℝ) < 550)
  linarith only [g,low_critical,cross_pos (by norm_num : (0:ℝ) < 300)
    (by norm_num : (0:ℝ) < 550) (by norm_num : (550:ℝ) < 700)]

theorem loss_exp : Real.exp 0.43 < 1.5375 := by
  have e := Real.exp_bound' (x:=0.43) (by norm_num) (by norm_num) (n:=8) (by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial] at e
  linarith only [e]

end BandPass

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
