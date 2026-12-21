/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularBundleGeometry

/-! # Weak current conservation of the inverse-radius winding -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Fields MeasureTheory Real
open scoped Interval ContDiff

theorem bundle_tangent (y u v w : Space) (R : ℝ) (p : DiskPoint) (t : ℝ) (hr : 0 < R + p 0) :
    (1 / (R + p 0)) • deriv (bundlePath y u v w R p) t = (-sin t) • u + cos t • v := by
  rw [bundlePath,ring_deriv,smul_smul,one_div,inv_mul_cancel₀ hr.ne',one_smul]

theorem bundle_weak (y u v w : Space) (R ρ I : ℝ) {φ : Space → ℝ} (hφ : ContDiff ℝ 1 φ) :
    I * diskMean R ρ (fun p => ∫ t in (0:ℝ)..2*π,
      fderiv ℝ φ (bundlePath y u v w R p t) (deriv (bundlePath y u v w R p) t)) = 0 := by
  have z (p : DiskPoint) : (∫ t in (0:ℝ)..2*π,
      fderiv ℝ φ (bundlePath y u v w R p t) (deriv (bundlePath y u v w R p) t)) = 0 := by
    let γ := bundlePath y u v w R p
    have sm : ContDiff ℝ ∞ γ := ring_smooth _ _ _ _
    have d (t : ℝ) : HasDerivAt (φ ∘ γ) (fderiv ℝ φ (γ t) (deriv γ t)) t :=
      ((hφ.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t
        (sm.differentiable (by simp) t).hasDerivAt
    have c : Continuous (fun t => fderiv ℝ φ (γ t) (deriv γ t)) :=
      ((hφ.continuous_fderiv one_ne_zero).comp sm.continuous).clm_apply (sm.continuous_deriv (by simp))
    have per : γ (2*π) = γ 0 := by
      simpa [γ,bundlePath] using ring_periodic (y + p 1 • w) u v (R + p 0) 0
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
      (c.intervalIntegrable _ _)).trans (by simp [per])
  simp [diskMean,z]

end PlasmaLean.Circular.CoilControl
