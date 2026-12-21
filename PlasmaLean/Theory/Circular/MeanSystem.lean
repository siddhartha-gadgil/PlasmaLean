/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Solving the two mean equations with determinant control -/

public section
namespace PlasmaLean.Circular

/-- Cramer's rule with explicit bounds on both unknowns. -/
theorem mean_system {P C d Z B D : ℝ} (ne : P*C+d*Z ≠ 0) :
    ∃ b t : ℝ, P*b+d*t=B ∧ -Z*b+C*t = -D ∧
      |b| ≤ (|C| * |B|+|d| * |D|)/|P*C+d*Z| ∧
      |t| ≤ (|Z| * |B|+|P| * |D|)/|P*C+d*Z| := by
  refine ⟨(C*B+d*D)/(P*C+d*Z), (Z*B-P*D)/(P*C+d*Z), ?_, ?_, ?_, ?_⟩
  · rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_eq_iff ne]
    ring
  · rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_eq_iff ne]
    ring
  · rw [abs_div]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    simpa only [abs_mul] using abs_add_le (C*B) (d*D)
  · rw [abs_div]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    simpa only [abs_mul] using abs_sub (Z*B) (P*D)

/-- The determinant remains separated from zero at a nonzero reference
twist when each of the three perturbations is small. -/
theorem mean_det_bound {P C d Z τ : ℝ} (hp : 3/4 ≤ P)
    (hc : |C-τ| ≤ |τ|/4) (hz : |d*Z| ≤ |τ|/4) :
    |τ|/4 ≤ |P*C+d*Z| := by
  have h : |τ| ≤ |C|+|C-τ| := by
    simpa only [sub_sub_cancel] using abs_sub C (C-τ)
  have h₁ : 3/4*|C| ≤ |P*C| := by
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ P)]
    exact mul_le_mul_of_nonneg_right hp (abs_nonneg C)
  have h₂ : |P*C| ≤ |P*C+d*Z| + |d*Z| := by
    simpa only [add_sub_cancel_right] using abs_sub (P*C+d*Z) (d*Z)
  linarith [abs_nonneg τ]

end PlasmaLean.Circular
