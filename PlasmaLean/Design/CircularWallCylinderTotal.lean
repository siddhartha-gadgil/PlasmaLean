/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallDirectionShellEndpoints

/-! # Total derivative and value estimate for a cylinder test -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


theorem cylinder_value {G : ℝ → Plane → ℂ} {h : ℝ}
    (c : Continuous (Function.uncurry G)) (ph : 0 < h) :
    (∫ p in cutBox h, ‖G p.1 p.2‖^2) = (2*π)^2 * ∫ r in (0:ℝ)..h, faceCost (G r) := by
  have int : IntegrableOn (fun p : BoxPoint => ‖G p.1 p.2‖^2) (cutBox h) :=
    (c.norm.pow 2).continuousOn.integrableOn_compact (compact_cutBox h)
  unfold IntegrableOn at int
  rw [cutBox, Measure.volume_eq_prod ℝ Plane, ← Measure.prod_restrict] at int ⊢
  rw [integral_prod _ int,intervalIntegral.integral_of_le ph.le,← integral_Icc_eq_integral_Ioc,
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro r _
  have cg : Continuous (fun q : Plane => ‖G r q‖^2) :=
    (c.comp (continuous_const.prodMk continuous_id)).norm.pow 2
  have ig := cg.continuousOn.integrableOn_compact (μ := volume)
    (isCompact_Icc.prod isCompact_Icc : IsCompact angularCell)
  unfold IntegrableOn at ig
  rw [Measure.volume_eq_prod ℝ ℝ,← Measure.prod_restrict] at ig ⊢
  dsimp only
  rw [integral_prod _ ig,faceCost_real,← mul_assoc,← mul_pow,mul_inv_cancel₀ two_pi_pos.ne',
    one_pow,one_mul]
  simp only [intervalIntegral.integral_of_le two_pi_pos.le,integral_Icc_eq_integral_Ioc]

theorem cylinder_total {F : ℝ → Plane → ℂ} (cf : ContDiff ℝ 1 (Function.uncurry F))
    {h : ℝ} (ph : 0 < h) :
    (∫ p in cutBox h, ‖fderiv ℝ (Function.uncurry F) p‖^2 + ‖F p.1 p.2‖^2) ≤
      4 * (2*π)^2 * ∫ r in (0:ℝ)..h, cylinderFirst F r := by
  have val : (∫ r in (0:ℝ)..h, faceCost (F r)) ≤ ∫ r in (0:ℝ)..h, cylinderFirst F r := by
    apply intervalIntegral.integral_mono_on ph.le
      ((faceCost_continuous (F := F) cf.continuous).intervalIntegrable ..)
      ((cylinder_continuous cf).intervalIntegrable ..)
    intro r _
    obtain ⟨d,e⟩ := cylinder_smooth cf
    have c (w) : Continuous (faceDx (F r) w) :=
      (d w).comp (continuous_const.prodMk continuous_id)
    have n : Continuous (normalDx F r) := e.comp (continuous_const.prodMk continuous_id)
    exact ((le_add_of_nonneg_right (faceCost_nonneg (c (1,0)))).trans
      (le_add_of_nonneg_right (faceCost_nonneg (c (0,1))))).trans
        (le_add_of_nonneg_right (faceCost_nonneg n))
  have int {f : BoxPoint → ℝ} (c : Continuous f) : IntegrableOn f (cutBox h) :=
    c.continuousOn.integrableOn_compact (compact_cutBox h)
  erw [integral_add (int ((cf.continuous_fderiv one_ne_zero).norm.pow 2))
    (int (cf.continuous.norm.pow 2)),cylinder_value (G := F) cf.continuous ph]
  exact (add_le_add (cylinder_derivative_bound cf ph)
    (mul_le_mul_of_nonneg_left val (sq_nonneg ((2:ℝ)*π)))).trans_eq (by ring)

end PlasmaLean.Circular.Construction.Flow.Persist
