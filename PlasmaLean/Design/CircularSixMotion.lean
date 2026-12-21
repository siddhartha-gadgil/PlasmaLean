/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSixStep

/-! # Motion schedule under sixth-power divisor losses -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries

theorem six_motion {M K e σ a : ℝ} (pe : 0 ≤ e) (p : 0 < σ) (pa : 0 < a)
    (small : radiusCost M K * e ≤ a*(budget σ)^5/2) (n : ℕ) :
    shiftCost M K (e / (2:ℝ)^(34*n)) (cut σ n) ≤ cut a n/2 := by
  rcases pe.eq_or_lt with h|_
  · subst e
    simpa [shiftCost,stepRadius] using (half_pos (cut_pos pa n)).le
  have pb : 0 < budget (cut σ n) := div_pos (pow_pos (cut_pos p n) _) (by norm_num)
  rw [shiftCost,stepRadius,div_le_iff₀ pb,div_le_iff₀ (pow_pos pb _),← mul_div_assoc]
  have rate : (1:ℝ) / 2^(34*n) ≤ ((1/2:ℝ)^n)^21 := by
    rw [← pow_mul,one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  rw [div_eq_mul_one_div]
  refine (mul_le_mul small rate (by positivity) (by unfold budget; positivity)).trans (le_of_eq ?_)
  unfold budget cut
  ring

end PlasmaLean.Circular.Construction.Flow.RotationSeries
