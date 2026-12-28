/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteMaterialPoint

/-! # The energy in material coordinates equals the Eulerian plasma energy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Material

variable {R : ℝ → Space ≃ₜ Space} {D : Set Space} {B : Space → Space}
    {t γ : ℝ}

private theorem pullback_value {Y : Space ≃ₜ Space} {x : Space}
    (h : 0 < (fderiv ℝ Y x).det) (B : Space → Space) (p γ : ℝ) :
    |(fderiv ℝ Y x).det| • plasmaDensity B Y p γ (Y x) =
      ‖fderiv ℝ Y x (B x)‖^2 / (fderiv ℝ Y x).det +
      2*p/(γ-1)*((fderiv ℝ Y x).det)^(1-γ) := by
  simp only [plasmaDensity,density,pushField,Y.symm_apply_apply,smul_eq_mul,norm_smul,
    Real.norm_eq_abs,abs_of_pos h,abs_of_pos (inv_pos.mpr h),Real.inv_rpow h.le,
    Real.rpow_sub h,Real.rpow_one]
  field_simp

theorem pullback (md : MeasurableSet D)
    (c : ContDiff ℝ 2 (fun z : ℝ × Space => R z.1 z.2))
    (j : ∀ x ∈ closure D, 0 < J R t x) (B : Space → Space) (μ p γ : ℝ) :
    plasmaEnergy D B (R t) (μ*p) γ = ∫ x in D, potentialAt B R μ p γ t x := by
  have ct : ContDiff ℝ 2 (R t) := c.comp (contDiff_const.prodMk contDiff_id)
  have d (x : Space) (_ : x ∈ D) :=
    (ct.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt (s := D)
  rw [plasmaEnergy,integral_image_eq_integral_abs_det_fderiv_smul volume md d
    (R t).injective.injOn]
  exact setIntegral_congr_fun md fun x hx =>
    pullback_value (Y := R t) (j x (subset_closure hx)) B (μ*p) γ

theorem kinetic_integrable (cp : IsCompact (closure D))
    (c : ContDiff ℝ 2 (fun z : ℝ × Space => R z.1 z.2)) (μ ρ t : ℝ) :
    IntegrableOn (fun x => μ*ρ*‖velocity R t x‖^2) D := by
  have v : Continuous (velocity R t) :=
    (smooth_velocity c).continuous.comp (continuous_const.prodMk continuous_id)
  exact ((continuous_const.mul (v.norm.pow 2)).continuousOn.integrableOn_compact
    cp).mono_set subset_closure

theorem kinetic_nonneg (R : ℝ → Space ≃ₜ Space) (D : Set Space) {μ ρ : ℝ}
    (pm : 0 ≤ μ) (pρ : 0 ≤ ρ) (t : ℝ) : 0 ≤ kinetic D R μ ρ t :=
  integral_nonneg fun _ => mul_nonneg (mul_nonneg pm pρ) (sq_nonneg _)

end Material

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
