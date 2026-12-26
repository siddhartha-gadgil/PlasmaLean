/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFlatCollar

/-! # Exact two-sided cylinder energy in coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open MeasureTheory CurvedFace

def boxFirst (F : ℝ → Plane → ℂ) (p : BoxPoint) : ℝ :=
  ‖fderiv ℝ (Function.uncurry F) p (1,0)‖^2 +
  ‖fderiv ℝ (Function.uncurry F) p (0,(1,0))‖^2 +
  ‖fderiv ℝ (Function.uncurry F) p (0,(0,1))‖^2 + ‖F p.1 p.2‖^2

variable {F : ℝ → Plane → ℂ}

theorem boxFirst_continuous (cf : ContDiff ℝ 1 (Function.uncurry F)) :
    Continuous (boxFirst F) := by
  have c (v : BoxPoint) : Continuous (fun p => ‖fderiv ℝ (Function.uncurry F) p v‖^2) :=
    ((cf.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm.pow 2
  exact (((c _).add (c _)).add (c _)).add (cf.continuous.norm.pow 2)

private theorem angular_cost {G : Plane → ℂ} (c : Continuous G) :
    (∫ q in angularCell, ‖G q‖^2) = (2*π)^2 * faceCost G := by
  have ig := (c.norm.pow 2).continuousOn.integrableOn_compact (μ := volume)
    (isCompact_Icc.prod isCompact_Icc : IsCompact angularCell)
  unfold IntegrableOn at ig
  unfold angularCell
  rw [Measure.volume_eq_prod ℝ ℝ,← Measure.prod_restrict] at ig ⊢
  erw [integral_prod _ ig]
  rw [faceCost_real,← mul_assoc,← mul_pow,mul_inv_cancel₀ two_pi_pos.ne',
    one_pow,one_mul]
  simp only [intervalIntegral.integral_of_le two_pi_pos.le,integral_Icc_eq_integral_Ioc]
  rfl

theorem angular_boxFirst (cf : ContDiff ℝ 1 (Function.uncurry F)) (r : ℝ) :
    (∫ q in angularCell, boxFirst F (r,q)) = (2*π)^2 * cylinderFirst F r := by
  obtain ⟨d,e⟩ := cylinder_smooth cf
  have ca (v) : Continuous (faceDx (F r) v) :=
    (d v).comp (continuous_const.prodMk continuous_id)
  have cn : Continuous (normalDx F r) := e.comp (continuous_const.prodMk continuous_id)
  have c := (smooth_face cf r).continuous
  have int {G : Plane → ℂ} (cg : Continuous G) : IntegrableOn (fun q => ‖G q‖^2) angularCell :=
    (cg.norm.pow 2).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have eq (q) : boxFirst F (r,q) = ‖F r q‖^2 + ‖faceDx (F r) (1,0) q‖^2 +
      ‖faceDx (F r) (0,1) q‖^2 + ‖normalDx F r q‖^2 := by
    have df := (cf.differentiable one_ne_zero (r,q)).hasFDerivAt
    have da (w) : faceDx (F r) w q = fderiv ℝ (Function.uncurry F) (r,q) (0,w) := by
      have u := df.comp q
        ((hasFDerivAt_const (𝕜 := ℝ) r q).prodMk (hasFDerivAt_id (𝕜 := ℝ) q))
      exact congrArg (fun l : Plane →L[ℝ] ℂ => l w) u.fderiv
    have dn : normalDx F r q = fderiv ℝ (Function.uncurry F) (r,q) (1,0) := by
      have dr := df.comp_hasDerivAt r ((hasDerivAt_id' r).prodMk (hasDerivAt_const r q))
      exact dr.deriv
    rw [da,da,dn]
    unfold boxFirst
    ring
  simp_rw [eq]
  have ia := int (ca (1,0))
  have ib := int (ca (0,1))
  erw [integral_add (((int c).add ia).add ib) (int cn),integral_add ((int c).add ia) ib,
    integral_add (int c) ia,angular_cost c,angular_cost (ca _),angular_cost (ca _),
    angular_cost cn,← mul_add,← mul_add,← mul_add]
  rfl

theorem box_cylinder (cf : ContDiff ℝ 1 (Function.uncurry F)) (h : ℝ) :
    (∫ p in cellBand h, boxFirst F p) = (2*π)^2 * ∫ r in Icc (-h) h, cylinderFirst F r := by
  have int := (boxFirst_continuous cf).continuousOn.integrableOn_compact (μ := volume)
    (compact_cellBand h)
  unfold IntegrableOn at int
  rw [cellBand,Measure.volume_eq_prod ℝ Plane,← Measure.prod_restrict] at int ⊢
  rw [integral_prod _ int,← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Icc (fun r _ => angular_boxFirst cf r)

theorem box_cylinder_le (cf : ContDiff ℝ 1 (Function.uncurry F))
    (int : Integrable (cylinderFirst F)) (h : ℝ) :
    (∫ p in cellBand h, boxFirst F p) ≤ (2*π)^2 * ∫ r, cylinderFirst F r := by
  rw [box_cylinder cf]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply setIntegral_le_integral int
  filter_upwards with r
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos two_pi_pos)
  rw [← angular_boxFirst cf]
  exact integral_nonneg (fun q => by unfold boxFirst; positivity)

end PlasmaLean.Circular.Construction.Flow.Persist
