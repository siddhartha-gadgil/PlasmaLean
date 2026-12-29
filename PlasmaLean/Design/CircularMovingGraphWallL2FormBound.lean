/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2Form

/-! # A bound on the second fundamental form from tangential derivatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {i o : CurvedFace} {X Y Z : Space → Space}
    {A B K N : Map3} {δ ε l m n : ℝ} {Ψ : Space ≃ₜ Space} {W : Set Space}

theorem form_bound (h : TraceCurvature i K A m)
    (pm : 0 < m) {q : Plane} (hq : q ∈ angularCell)
    (cn : ContDiff ℝ 1 N) (ca : ContDiff ℝ 1 A)
    (imm : Function.Injective (fderiv ℝ K q)) (un : ‖N q‖ = 1)
    (t : ∀ z, ⟪A z,N z⟫ = 0) (tan : ∃ u, fderiv ℝ K q u = A q) :
    |faceJac K q * secondForm K N A q| ≤ m * i.area q := by
  obtain ⟨u,hu⟩ := tan
  have pj : 0 ≤ faceJac K q := Real.sqrt_nonneg _
  have pa : 0 < i.area q := jac_positive i.toClockFace q
  rw [secondForm_eq imm cn ca t hu]
  by_cases z : u = 0
  · rw [z,map_zero,inner_zero_left,mul_zero,abs_zero]
    exact (mul_pos pm pa).le
  have pu := norm_pos_iff.mpr z
  have e := h q hq (‖u‖⁻¹ • u) (norm_smul_inv_norm z)
  rw [map_smul,hu,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < ‖u‖⁻¹),
    ← mul_assoc,← mul_assoc] at e
  have b := lt_of_mul_lt_mul_right e (norm_nonneg (A q))
  rw [← div_eq_mul_inv,lt_div_iff₀ pu] at b
  rw [abs_mul,abs_of_nonneg pj]
  apply (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) pj).trans
  rw [un,mul_one]
  exact (mul_le_mul_of_nonneg_left ((fderiv ℝ A q).le_opNorm u) pj).trans
    (by rw [← mul_assoc]; exact b.le)

theorem form_lower (ck : ContDiff ℝ 2 K) (cn : ContDiff ℝ 1 N)
    (imm : ∀ q, Function.Injective (fderiv ℝ K q))
    (ca : ContDiff ℝ 1 A) (cb : ContDiff ℝ 1 B)
    (tx : ∀ q, ∃ u, fderiv ℝ K q u = A q)
    (ty : ∀ q, ∃ u, fderiv ℝ K q u = B q)
    (ort : ∀ q v, ⟪fderiv ℝ K q v,N q⟫ = 0) (un : ∀ q, ‖N q‖ = 1)
    (pm : 0 < m) (pn : 0 < n)
    (hx : TraceCurvature i K A m) (hy : TraceCurvature i K B n)
    (f : Label) (cf : Continuous f) :
    -((m+n) * weightedRow i f f) ≤ Load.potential (curvatureCost K N A B) f := by
  have ca' : Continuous i.area := jac_cont i.toClockFace
  have cj := curvature_continuous ck cn imm ca cb
  have normalA (q) : ⟪A q,N q⟫ = 0 := by
    obtain ⟨u,h⟩ := tx q
    rw [← h,ort]
  have normalB (q) : ⟪B q,N q⟫ = 0 := by
    obtain ⟨u,h⟩ := ty q
    rw [← h,ort]
  rw [weightedRow,Load.potential,← neg_mul,← integral_const_mul]
  apply integral_mono_ae (cell_integrable (continuous_const.mul ((ca'.mul cf).mul cf)))
    (cell_integrable (cj.mul (cf.pow 2)))
  filter_upwards [ae_cell] with q hq
  have a := (abs_le.mp (form_bound hx pm hq cn ca (imm q) (un q) normalA (tx q))).1
  have b := (abs_le.mp (form_bound hy pn hq cn cb (imm q) (un q) normalB (ty q))).2
  change -(m+n) * (i.area q * f q * f q) ≤ curvatureCost K N A B q * f q ^ 2
  rw [curvatureCost]
  exact le_trans (le_of_eq (by ring : -(m+n) * (i.area q * f q * f q) =
    (-(m * i.area q) - n * i.area q) * f q ^ 2))
    (mul_le_mul_of_nonneg_right (by rw [mul_sub]; exact sub_le_sub a b) (sq_nonneg _))

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
