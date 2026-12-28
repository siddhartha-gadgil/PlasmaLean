/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakVelocity

/-! # From the speed comparison to an ambient vector-jump estimate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval NNReal

open Metric

open JetData

open PlasmaLean.Circular.Construction.Flow Persist
open scoped RealInnerProductSpace

namespace MetricSheet

variable {t m M β x y δ B : ℝ} {K Y : Map3} {S : MetricSheet t m M β}


/-- Pressure controls the change in length. The difference of direction
is evaluated before returning to physical length. -/
theorem vector_error {X Y : Space} {w : ℝ} (h : 0 < w) (p : 0 ≤ t) (e : ‖X‖^2 = ‖Y‖^2+2*t) :
    ‖X-Y‖ ≤ √(2*t)+2*‖X-w • Y‖ := by
  have dist : ‖w • Y - Y‖ = |‖w • Y‖ - ‖Y‖| := by
    rw [show w • Y - Y = (w-1) • Y by rw [sub_smul,one_smul],norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos h,← sub_one_mul,abs_mul,abs_of_nonneg (norm_nonneg Y)]
  have l : |‖X‖ - ‖Y‖| ≤ √(2*t) := by
    have j : ‖Y‖ ≤ ‖X‖ := by nlinarith [norm_nonneg X]
    rw [abs_of_nonneg (sub_nonneg.mpr j)]
    apply Real.le_sqrt_of_sq_le
    nlinarith [mul_nonneg (sub_nonneg.mpr j) (norm_nonneg Y)]
  have u := norm_sub_le_norm_sub_add_norm_sub X (w • Y) Y
  rw [dist] at u
  have c := abs_sub_le ‖w • Y‖ ‖X‖ ‖Y‖
  have j := abs_norm_sub_norm_le (w • Y) X
  rw [norm_sub_rev] at j
  linarith

def speedCost (δ B m M : ℝ) := 2*((B+2)*(3*M+m/3)*√(B/δ))

theorem gradient_bound (eq : S.g = induced K Y) (seed : MarkedSeed K Y x β)
    (r : S.g.RealBounds S.F δ B) (pd : 0 < δ) (pb : 0 < B) (ht : t ∈ Icc (0:ℝ) 1)
    {b : ℝ} (g : TiltGraph (S.g.H t) (S.g.V t) (1/2) 2 y b)
    (inside : ∀ z, (z,g.mom z) ∈ S.U.S)
    (z : ℝ × ℝ)
    (gap : |S.g.V t z (g.mom z)-x| ≤ (3*M+m/3)*|β|)
    (en : ‖surfaceGrad K g.F z‖^2 = ‖Y z‖^2 + 2*t) :
    ‖surfaceGrad K g.F z-Y z‖ ≤ √(2*t) + speedCost δ B m M * |β| := by
  obtain ⟨w,⟨pw,le⟩,e⟩ := vector eq r pd pb ht g inside z
  obtain ⟨a,pa,h⟩ := seed.vel z
  refine le_trans (vector_error (mul_pos pw pa) ht.1 en) (add_le_add le_rfl ?_)
  rw [e,mul_smul,← h,← smul_sub,← map_sub,
    show (S.g.V t z (g.mom z),1) - (x,1) =
      (S.g.V t z (g.mom z)-x) • ((1,0) : ℝ × ℝ) by ext <;> simp,
    map_smul,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos pw]
  refine le_trans (b:=2*((B+2)*(((3*M+m/3)*|β|)*√(B/δ)))) ?_ (le_of_eq ?_)
  · exact mul_le_mul_of_nonneg_left
      (mul_le_mul le (mul_le_mul gap (first_size seed eq r pd z) (norm_nonneg _)
        ((abs_nonneg _).trans gap)) (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (by positivity))
      (by norm_num)
  unfold speedCost
  ring

end MetricSheet

end PlasmaLean.Circular.CoilControl.Newton
