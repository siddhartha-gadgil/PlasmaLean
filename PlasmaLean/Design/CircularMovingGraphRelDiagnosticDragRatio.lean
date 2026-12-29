/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticDragEndpoints

/-! # Uniform comparison of the two drag crossing intervals -/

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

variable {u v c : ℝ}

theorem log_inc_upper (p : 0 < u) (q : 0 < v) :
    Real.log v - Real.log u ≤ (v-u)/u := by
  rw [← Real.log_div q.ne' p.ne',sub_div,div_self p.ne']
  exact Real.log_le_sub_one_of_pos (div_pos q p)

theorem log_inc_lower (p : 0 < u) (q : 0 < v) :
    (v-u)/v ≤ Real.log v - Real.log u := by
  have h := log_inc_upper q p
  rw [show (u-v)/v = -((v-u)/v) by ring] at h
  linarith only [h]

/-- A direct log-increment bound suffices for the linear contrast.
There is no need to differentiate the ratio. -/
theorem log_rise (p : 0 < u) (q : u ≤ speedCube 700) :
    0.919*(Real.log (speedCube 1300 + speedCube 700) -
      Real.log (speedCube 1300 + u)) ≤
    0.675*(Real.log (speedCube 550 + speedCube 700) -
      Real.log (speedCube 550 + u)) := by
  have b := positive (by norm_num : (0:ℝ) < 550)
  have a := positive (by norm_num : (0:ℝ) < 1300)
  have f : 0.919/(speedCube 1300 + u) ≤
      0.675/(speedCube 550 + speedCube 700) := by
    apply (div_le_div_iff₀ (add_pos a p) (add_pos b (p.trans_le q))).mpr
    linarith only [cube_1300.1,cube_550.2,cube_700.2,p]
  calc
    _ ≤ 0.919*((speedCube 1300 + speedCube 700 -
        (speedCube 1300 + u))/(speedCube 1300 + u)) :=
      mul_le_mul_of_nonneg_left (log_inc_upper (add_pos a p)
        (add_pos a (p.trans_le q))) (by norm_num)
    _ = 0.919/(speedCube 1300 + u) * (speedCube 700-u) := by ring
    _ ≤ 0.675/(speedCube 550 + speedCube 700) * (speedCube 700-u) :=
      mul_le_mul_of_nonneg_right f (sub_nonneg.mpr q)
    _ = 0.675*((speedCube 550 + speedCube 700 -
        (speedCube 550 + u))/(speedCube 550 + speedCube 700)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (log_inc_lower (add_pos b p)
      (add_pos b (p.trans_le q))) (by norm_num)

theorem contrast (p : 0 < c) (q : c ≤ 700) :
    0.244 * cross c 6100 1300 < 0.675 * cross c 1300 550 := by
  have a : (0:ℝ) < 6100 := by norm_num
  have b : (0:ℝ) < 1300 := by norm_num
  have d : (0:ℝ) < 550 := by norm_num
  have m := cube_mono p q
  have g := log_rise (positive p) m
  have h := Real.log_le_log (add_pos (positive a) (positive p))
    (add_le_add_right m (speedCube 6100))
  obtain ⟨r,s⟩ := high_critical
  rw [cross_sub (p.trans_le q) b d] at r
  rw [cross_sub (p.trans_le q) a b] at s
  rw [cross_sub p a b, cross_sub p b d]
  linarith only [g,h,r,s]

end Drag

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
