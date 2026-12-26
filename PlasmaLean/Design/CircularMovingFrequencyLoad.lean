/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFrequencyDecay

/-! # The pressure load on the differentiated Fourier test -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Frequency

variable {ι : Type*} [Fintype ι] {s : ℕ}

theorem weight_step (hs : 2 ≤ s) (k : ℤ × ℤ) :
    R k 0 ^ s = weight s k * R k 0 := by
  rw [weight,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ s)]

theorem derivative_sq (hs : 2 ≤ s) (k : ℤ × ℤ) :
    derivative s k ^ 2 = R k 0 ^ s * weight s k := by
  rw [derivative,mul_pow,Real.sq_sqrt (zero_le_one.trans (one_le k 0)),weight_step hs]
  ring

theorem energy_eq (hs : 2 ≤ s) (k : ι → ℤ × ℤ) (z : ι → ℝ) :
    (∑ i, (R (k i) 0 ^ s * z i)^2) =
      ∑ i, R (k i) 0 * (derivative s (k i) * z i)^2 := by
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_pow (derivative s (k i)),derivative_sq hs,weight_step hs]
  ring

theorem load_bound (hs : 2 ≤ s) (k : ι → ℤ × ℤ) (z f : ι → ℝ) :
    |∑ i, derivative s (k i)^2 * z i * f i| ≤
      Real.sqrt (∑ i, (R (k i) 0 ^ s * z i)^2) *
      Real.sqrt (∑ i, (weight s (k i) * f i)^2) := by
  have eq (i) : derivative s (k i)^2 * z i * f i =
      (R (k i) 0 ^ s * z i) * (weight s (k i) * f i) := by
    rw [derivative_sq hs]
    ring
  simp_rw [eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [abs_mul (R _ _ ^ _ * _)]
  simpa only [sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun i => |R (k i) 0 ^ s * z i|) (fun i => |weight s (k i) * f i|)

end PlasmaLean.Circular.Construction.Flow.Persist.Frequency
