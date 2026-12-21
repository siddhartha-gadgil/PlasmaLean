/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPrepareJet

/-! # Lower bounds for the mean from coercivity on the real torus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton

open Real MeasureTheory

private def turn (f : ℝ → ℂ) := (2*π)⁻¹ • ∫ t in (0:ℝ)..2*π, f t

private theorem turn_re {f : ℝ → ℂ} {m : ℝ} (cf : Continuous f)
    (lo : ∀ t : ℝ, m ≤ (f t).re) : m ≤ (turn f).re := by
  have pos : (0:ℝ) < 2*π := by positivity
  have bound := intervalIntegral.integral_mono_on (μ := volume) pos.le
    (continuous_const.intervalIntegrable _ _) ((Complex.continuous_re.comp cf).intervalIntegrable _ _) (fun t _ => lo t)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at bound
  change m ≤ Complex.reCLM ((2*π)⁻¹ • ∫ t in (0:ℝ)..2*π, f t)
  rw [map_smul, ← Complex.reCLM.intervalIntegral_comp_comm (cf.intervalIntegrable _ _),
    smul_eq_mul, le_inv_mul_iff₀ pos]
  exact bound

theorem mean_re_lower {s A m : ℝ} {f : Angular} (ps : 0 < s)
    (h : StripFunction s A f) (lo : ∀ x y : ℝ, m ≤ (f (x,y)).re) : m ≤ (mean f).re := by
  have eq : mean f = turn (fun y => turn (fun x => f (x,y))) := by
    simp [mean, coeff2, row, coeff1, turn, Complex.real_smul]
  rw [eq]
  apply turn_re
  · unfold turn
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun y x : ℝ => f (x,y))
      ((h.trace ps).comp continuous_swap) 0 (2*π)).const_smul ((2*π)⁻¹)
  · intro y
    exact turn_re ((h.trace ps).comp (continuous_id.prodMk continuous_const)) (fun x => lo x y)

theorem mean_coercive {s A m : ℝ} {f : Angular} (ps : 0 < s) (h : StripFunction s A f)
    (lo : ∀ x y : ℝ, m ≤ (f (x,y)).re) : m ≤ ‖mean f‖ :=
  (mean_re_lower ps h lo).trans (Complex.re_le_norm _)

end PlasmaLean.Circular.CoilControl.Newton
