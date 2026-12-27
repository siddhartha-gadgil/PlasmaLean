/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelBackgroundPole
public import PlasmaLean.Design.CircularMovingNewtonMass
public import PlasmaLean.Design.CircularMovingWeakCross
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import PlasmaLean.Design.CircularMovingGraphPulseFamily

/-! # Incident fields for the relativistic phase transport -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.RelBackground
open Fields MeasureTheory Set Filter Topology MaxwellGroup CoilControl
open Bath.Burn.Rel.Flight Bath.Burn.Rel.Flight.Species
open scoped ENNReal NNReal ContDiff
open Newtonian Fields.QSRank Vacuum SmoothBoundary Metric
open scoped RealInnerProductSpace

variable {ψ : Space → ℝ} (c : ContDiff ℝ 1 ψ) (k : HasCompactSupport ψ)
include c k

theorem radial_test (y : Space) :
    (∫ x, fderiv ℝ ψ x (inverseCube (x-y))) = -(4 * Real.pi) * ψ y := by
  have t := negative_limit y (c.continuous_fderiv one_ne_zero) (k.fderiv ℝ)
  simp only [map_neg,integral_neg] at t
  have u := (density_limit y c.continuous).neg
  have e : (fun r => ∫ x, fderiv ℝ ψ x (negative r (x-y))) =ᶠ[𝓝[>] 0]
      (fun r => -(∫ x, ψ x * -Newtonian.density y r x)) := by
    filter_upwards [self_mem_nhdsWithin] with r pr
    change 0 < r at pr
    let V := (pole univ y pr).Y
    have cv := (pole univ y pr).cy
    have i : Integrable (fun x => fderiv ℝ ψ x (V x)) :=
      ((c.continuous_fderiv one_ne_zero).clm_apply cv.continuous).integrable_of_hasCompactSupport
        (by
          apply HasCompactSupport.of_support_subset_isCompact (k.fderiv ℝ).isCompact
          intro x hx
          by_contra h
          exact hx (by simp [image_eq_zero_of_notMem_tsupport h]))
    change (∫ x, fderiv ℝ ψ x (V x)) = _
    rw [← add_eq_zero_iff_eq_neg,← integral_add i (density_integrable y pr c.continuous)]
    refine Eq.trans ?_ (integral_fieldDiv_eq_zero (c.smul cv) k.smul_right)
    apply integral_congr_ae
    filter_upwards with x
    erw [fieldDiv_smul (c.differentiable one_ne_zero x) (cv.differentiable one_ne_zero x),
      pole_div]
    rfl
  have h := tendsto_nhds_unique (t.congr' e) u
  rw [mass_eq_four_pi] at h
  exact neg_injective h

theorem angular_test (y j : Space) :
    (∫ x, fderiv ℝ ψ x (cross j (inverseCube (x-y)))) = 0 := by
  let A := fun x => (fderiv ℝ ψ x).comp (crossBilinear j)
  have ca : Continuous A := (c.continuous_fderiv one_ne_zero).clm_comp continuous_const
  have ka : HasCompactSupport A := by
    apply HasCompactSupport.of_support_subset_isCompact (k.fderiv ℝ).isCompact
    intro x hx
    by_contra h
    exact hx (by simp [A,image_eq_zero_of_notMem_tsupport h])
  have t := negative_limit y ca ka
  have e : (fun r => ∫ x, A x (negative r (x-y))) =ᶠ[𝓝[>] 0] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin] with r pr
    change 0 < r at pr
    let V := (pole univ y pr).Y
    have cu : ContDiff ℝ 2 (pole univ y pr).u :=
      contDiff_const.mul (Newtonian.regular.comp (show ContDiff ℝ 2 (fun x => r⁻¹ • (x-y)) by fun_prop))
    have g : gradient (pole univ y pr).u = V := by
      funext x
      apply ext_inner_right ℝ
      intro v
      rw [inner_gradient_left]
      exact (pole univ y pr).grad x (mem_univ _) v
    have cv := (pole univ y pr).cy
    have z (x) : fieldCurl V x = 0 := by rw [← g]; exact (gradient_test cu).2 x
    have cw := (contDiff_const (c := crossBilinear j)).clm_apply cv
    refine Eq.trans ?_ (integral_fieldDiv_eq_zero (c.smul cw) k.smul_right)
    apply integral_congr_ae
    filter_upwards with x
    have d := cross_div_zero (differentiableAt_const (𝕜 := ℝ) j) (cv.differentiable one_ne_zero x)
      (by simp [fieldCurl,curlOp]) (z x)
    erw [fieldDiv_smul (c.differentiable one_ne_zero x) (cw.differentiable one_ne_zero x),
      d,mul_zero,add_zero]
    rfl
  have h := tendsto_nhds_unique (t.congr' e) tendsto_const_nhds
  simp only [map_neg,integral_neg,neg_eq_zero] at h
  exact h

end PlasmaLean.Circular.Construction.Flow.Persist.RelBackground
