/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticDragRatio

/-! # Uniform age-window test for drag -/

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

variable {τ c t e x y z : ℝ}

theorem cross_antitone (a : 0 < c) (b : c ≤ z) (r : 0 < y) (s : y ≤ x) :
    cross z x y ≤ cross c x y := by
  have m := positive r
  have n := positive (r.trans_le s)
  have j := positive a
  have k := positive (a.trans_le b)
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 3)
  apply Real.log_le_log (div_pos (add_pos n k) (add_pos m k))
  apply (div_le_div_iff₀ (add_pos m k) (add_pos m j)).mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr (cube_mono r s))
    (sub_nonneg.mpr (cube_mono a b))]

/-- Two successive age intervals, together with a uniform upper bound L
for the first length. The contrast estimate is independent of the birth energy. -/
structure Windows (H L D t : ℝ) : Prop where
  first : 0 < H
  upper : H ≤ L
  extra : 0 < D
  inside : H + D ≤ t
  gap : 0.244 * L < 0.675 * D

theorem uniform (p : 0 < τ) (q : c ∈ Icc 300 700) (r : e ∈ Ioo 1700 6100)
    (s : 1.10 * τ ≤ t) :
    Windows (τ * cross c e 1300) (τ * cross c 6100 1300) (τ * cross c 1300 550) t := by
  have z : (0:ℝ) < 300 := by norm_num
  have h := z.trans_le q.1
  have a : (0:ℝ) < 1300 := by norm_num
  have b : (0:ℝ) < 550 := by norm_num
  have j : 1300 < e := lt_trans (by norm_num : (1300:ℝ) < 1700) r.1
  have k := a.trans j
  refine ⟨mul_pos p (cross_pos h a j),
    mul_le_mul_of_nonneg_left (cross_mono h a k r.2.le) p.le,
    mul_pos p (cross_pos h b (by norm_num)), ?_, ?_⟩
  · rw [← mul_add, cross_add h k a b]
    have u := (cross_mono h b k r.2.le).trans
      (cross_antitone z q.1 b (by norm_num))
    exact (mul_le_mul_of_nonneg_left (u.trans low_critical.le) p.le).trans
      ((mul_comm _ _).trans_le s)
  linarith only [mul_lt_mul_of_pos_left (contrast h q.2) p]

end Drag

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
