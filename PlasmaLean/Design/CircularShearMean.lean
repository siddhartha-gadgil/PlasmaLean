/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularIterationPrepared

/-! # Mean shear from one-sided bounds on the real axis -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open Real MeasureTheory

theorem avg_re_lower {f : ℂ → ℂ} {c : ℝ} (cf : Continuous (fun t : ℝ => f t))
    (lo : ∀ t : ℝ, c ≤ (f t).re) : c ≤ (avg f).re := by
  have bound := intervalIntegral.integral_mono_on (μ := volume) two_pi_pos.le
    (continuous_const.intervalIntegrable _ _) ((Complex.continuous_re.comp cf).intervalIntegrable _ _)
    (fun t _ => lo t)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at bound
  have eq : avg f = (2*π)⁻¹ • ∫ x : ℝ in 0..2*π, f x := by
    simp [avg_eq,Complex.real_smul]
  rw [eq]
  change c ≤ Complex.reCLM ((2*π)⁻¹ • ∫ t in (0:ℝ)..2*π, f t)
  rw [map_smul, ← Complex.reCLM.intervalIntegral_comp_comm (cf.intervalIntegrable _ _),
    smul_eq_mul, le_inv_mul_iff₀ two_pi_pos]
  exact bound

theorem shear_mean {f : ℂ → ℂ} {c : ℝ} (cf : Continuous (fun t : ℝ => f t))
    (sign : (∀ t : ℝ, c ≤ (f t).re) ∨ (∀ t : ℝ, (f t).re ≤ -c)) : c ≤ ‖avg f‖ := by
  rcases sign with lo|hi
  · exact (avg_re_lower cf lo).trans (Complex.re_le_norm _)
  have bound := avg_re_lower (f := fun t => -f t) (c := c) cf.neg
    (fun t => by rw [Complex.neg_re]; exact le_neg.mpr (hi t))
  simpa [avg_eq,intervalIntegral.integral_neg] using bound.trans (Complex.re_le_norm _)

end PlasmaLean.Circular.Construction.Flow.RotationSeries
