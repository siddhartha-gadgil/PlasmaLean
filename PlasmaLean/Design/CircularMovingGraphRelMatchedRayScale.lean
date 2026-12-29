/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRayBound

/-! # Spatial scaling on either half of a segment -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Ray
open Vacuum QSRank


variable {t : ℝ} {z y : Space} {G : Space → Space}

theorem scaled_derivative (d : DifferentiableAt ℝ G (base t z y)) :
    fderiv ℝ (fun x => t⁻¹ ^ 3 • G (base t x y)) z =
      t⁻¹ ^ 4 • fderiv ℝ G (base t z y) := by
  have b : HasFDerivAt (fun x => base t x y)
      (t⁻¹ • ContinuousLinearMap.id ℝ Space) z :=
    ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const _).fun_const_smul _
  have r := (d.hasFDerivAt.comp z b).fun_const_smul (t⁻¹ ^ 3)
  change fderiv ℝ (fun x => t⁻¹ ^ 3 • (G ∘ fun x => base t x y) x) z = _
  rw [r.fderiv]
  ext v
  simp [smul_smul,pow_succ _ 3]

theorem scaled_bounds (ht : t ∈ times) (d : DifferentiableAt ℝ G (base t z y)) :
    ‖t⁻¹ ^ 3 • G (base t z y)‖ ≤ 16 * ‖G (base t z y)‖ ∧
    ‖fderiv ℝ (fun x => t⁻¹ ^ 3 • G (base t x y)) z‖ ≤
      16 * ‖fderiv ℝ G (base t z y)‖ := by
  have p := time_pos ht
  have e := time_inverse ht
  rw [scaled_derivative d,norm_smul,norm_smul,Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  constructor
  · exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (by positivity) e 3).trans (by norm_num)) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (by positivity) e 4).trans (by norm_num)) (norm_nonneg _)

theorem applied_bound {A : Space → Space →L[ℝ] Space} {f : Space → Space}
    (p : DifferentiableAt ℝ A z) (q : DifferentiableAt ℝ f z) :
    ‖fderiv ℝ (fun x => A x (f x)) z‖ ≤
      ‖A z‖ * ‖fderiv ℝ f z‖ + ‖fderiv ℝ A z‖ * ‖f z‖ := by
  rw [(p.hasFDerivAt.clm_apply q.hasFDerivAt).fderiv]
  refine (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) ?_)
  have h := (fderiv ℝ A z).flip.le_opNorm (f z)
  simpa using h

theorem applied_const {A : Space → Space →L[ℝ] Space} (p : DifferentiableAt ℝ A z)
    (v : Space) : ‖fderiv ℝ (fun x => A x v) z‖ ≤ ‖fderiv ℝ A z‖ * ‖v‖ := by
  simpa using applied_bound p (differentiableAt_const v)

theorem flat {g : Space → Space} (h : g =ᶠ[𝓝 z] 0) :
    g z = 0 ∧ fderiv ℝ g z = 0 :=
  ⟨h.eq_of_nhds,by rw [h.fderiv_eq]; simp⟩

end Ray

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
