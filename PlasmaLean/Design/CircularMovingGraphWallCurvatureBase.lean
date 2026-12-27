/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphMovedJump
public import PlasmaLean.Design.CircularMovingGraphLoadShift
public import PlasmaLean.Design.CircularMovingGraphIdealTraceGap
public import PlasmaLean.Design.CircularMovingGraphClosedSides


/-! # Curvature control by tangential derivatives of the physical traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
open PhaseData Stress Metric Persist
namespace Persist.GraphMetric
open CoilControl SmoothBoundary Frequency CurvedFace
open scoped RealInnerProductSpace


/-- A bound on each physical pressure derivative expressed in surface variables. -/
def TraceCurvature (i : CurvedFace) (K B : Map3) (m : ℝ) :=
  ∀ q ∈ angularCell, ∀ u : Plane, ‖u‖ = 1 →
    faceJac K q * (‖fderiv ℝ B q‖ * ‖B q‖) < m * i.area q * ‖fderiv ℝ K q u‖

private theorem symmetric (L : Space →L[ℝ] Space) (h : curlOp L = 0) (u v : Space) :
    ⟪L u, v⟫ = ⟪L v, u⟫ := by
  rw [curlOp_eq_zero_iff] at h
  have key (w : Space) :
      L w = w 0 • L (coordVec 0) + w 1 • L (coordVec 1) + w 2 • L (coordVec 2) := by
    conv_lhs => rw [show w = w 0 • coordVec 0 + w 1 • coordVec 1 + w 2 • coordVec 2 by
      ext i; fin_cases i <;> simp]
    simp only [map_add, map_smul]
  rw [key u, key v]
  simp only [inner_add_left, inner_smul_left, PiLp.inner_apply, Fin.sum_univ_three,
    RCLike.inner_apply, conj_trivial]
  rw [h 1 0, h 2 0, h 2 1]
  ring

private theorem magnetic_derivative {X : Space → Space} {x : Space}
    (c : DifferentiableAt ℝ X x) (n : Space) :
    HasDerivAt (fun t : ℝ => ‖X (x+t • n)‖^2/2)
      ⟪fderiv ℝ X x n,X x⟫ 0 := by
  have path : HasDerivAt (fun t : ℝ => x + t • n) n 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const n).const_add x
  have d : DifferentiableAt ℝ X (x + (0:ℝ) • n) := by simpa
  simpa [real_inner_comm] using ((d.hasFDerivAt.comp_hasDerivAt 0 path).norm_sq.div_const 2)

theorem TraceCurvature.bound {i : CurvedFace} {K : Map3} {m : ℝ}
    {X : Space → Space} (h : TraceCurvature i K (X ∘ K) m)
    (pm : 0 < m) {q : Plane} (hq : q ∈ angularCell)
    (ck : DifferentiableAt ℝ K q) (dx : DifferentiableAt ℝ X (K q))
    (curl : fieldCurl X (K q) = 0) (tan : ∃ u, fderiv ℝ K q u = X (K q))
    (n : Space) (un : ‖n‖ = 1) :
    |faceJac K q * ⟪fderiv ℝ X (K q) n,X (K q)⟫| ≤ m * i.area q := by
  obtain ⟨u,hu⟩ := tan
  have pj : 0 ≤ faceJac K q := Real.sqrt_nonneg _
  have pa : 0 < i.area q := jac_positive i.toClockFace q
  by_cases z : u = 0
  · rw [← hu,z,map_zero,inner_zero_right,mul_zero,abs_zero]
    exact (mul_pos pm pa).le
  have pu := norm_pos_iff.mpr z
  have e := h q hq (‖u‖⁻¹ • u) (norm_smul_inv_norm z)
  rw [map_smul,hu,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < ‖u‖⁻¹),
    Function.comp_apply,← mul_assoc,← mul_assoc] at e
  by_cases zero : X (K q) = 0
  · rw [zero,inner_zero_right,mul_zero,abs_zero]; exact (mul_pos pm pa).le
  have b := lt_of_mul_lt_mul_right e (norm_nonneg (X (K q)))
  rw [← div_eq_mul_inv,lt_div_iff₀ pu] at b
  rw [abs_mul,abs_of_nonneg pj,symmetric _ curl,
    ← hu,← ContinuousLinearMap.comp_apply,← fderiv_comp q dx ck]
  apply (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) pj).trans
  rw [un,mul_one]
  exact (mul_le_mul_of_nonneg_left ((fderiv ℝ (X ∘ K) q).le_opNorm u) pj).trans
    (by rw [← mul_assoc]; exact b.le)

theorem curvature_potential {i : CurvedFace} {K N : Map3} {X Y : Space → Space}
    {U V : Set Space} {m n : ℝ} (pm : 0 < m) (pn : 0 < n)
    (hx : TraceCurvature i K (X ∘ K) m) (hy : TraceCurvature i K (Y ∘ K) n)
    (ck : ContDiff ℝ 3 K) (imm : ∀ z, Function.Injective (fderiv ℝ K z))
    (cn : Continuous N) (un : ∀ q, ‖N q‖ = 1)
    (ou : IsOpen U) (ov : IsOpen V) (cx : ContDiffOn ℝ 1 X U) (cy : ContDiffOn ℝ 1 Y V)
    (sub : range K ⊆ U ∩ V)
    (zx : ∀ q, fieldCurl X (K q) = 0) (zy : ∀ q, fieldCurl Y (K q) = 0)
    (tx : ∀ q, ∃ u, fderiv ℝ K q u = X (K q)) (ty : ∀ q, ∃ u, fderiv ℝ K q u = Y (K q))
    (f : Label) (cf : Continuous f) :
    -((m+n) * weightedRow i f f) ≤ Load.potential (normalJump K N X Y) f := by
  have ca : Continuous i.area := jac_cont i.toClockFace
  have cj := normalJump_continuous ck imm cn ou ov cx cy sub
  rw [weightedRow,Load.potential,← neg_mul,← integral_const_mul]
  apply integral_mono_ae (cell_integrable (continuous_const.mul ((ca.mul cf).mul cf)))
    (cell_integrable (cj.mul (cf.pow 2)))
  have cell : cellMeasure = (volume : Measure Plane).restrict angularCell := by
    rw [cellMeasure,Measure.restrict_congr_set Ioc_ae_eq_Icc,Measure.prod_restrict,
      Measure.volume_eq_prod ℝ ℝ]
    rfl
  rw [cell]
  filter_upwards [ae_restrict_mem (isCompact_Icc.prod isCompact_Icc).measurableSet] with q hq
  have dx := (cx.contDiffAt (ou.mem_nhds (sub (mem_range_self q)).1)).differentiableAt one_ne_zero
  have dy := (cy.contDiffAt (ov.mem_nhds (sub (mem_range_self q)).2)).differentiableAt one_ne_zero
  have dk := ck.differentiable (by norm_num) q
  have a := (abs_le.mp (hx.bound pm hq dk dx (zx q) (tx q) _ (un q))).1
  have b := (abs_le.mp (hy.bound pn hq dk dy (zy q) (ty q) _ (un q))).2
  have e := (normalJump_deriv ou ov cx cy sub N q).unique
    (((magnetic_derivative dx (N q)).sub (magnetic_derivative dy (N q))).const_mul (faceJac K q))
  change -(m+n) * (i.area q * f q * f q) ≤ normalJump K N X Y q * f q ^ 2
  rw [e]
  exact le_trans (le_of_eq (by ring : -(m+n) * (i.area q * f q * f q) =
    (-(m * i.area q) - n * i.area q) * f q ^ 2))
    (mul_le_mul_of_nonneg_right (by rw [mul_sub]; exact sub_le_sub a b) (sq_nonneg _))

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
