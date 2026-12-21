/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWidthConstruction

/-! # Irrational rotation of each good magnetic section -/

public section
namespace PlasmaLean.Circular.Construction.Flow
open Real CircleEquation

variable {τ s r : ℝ}

/-- No positive iterate of the lifted shift is an integral number of turns. -/
theorem GoodFrequency.nonresonant (hf : GoodFrequency τ s r) (ht : τ ≠ 0) (hs : s ≠ 0)
    {n : ℕ} (hn : 0 < n) (k : ℤ) : (n : ℝ)*shift τ s r ≠ k*(2*π) := by
  intro eq
  have one : wave n (shift τ s r) = 1 := by
    rw [wave,eq]
    push_cast
    rw [mul_assoc,Complex.exp_int_mul_two_pi_mul_I]
  have h := (response_bound hf ht hs hn).1
  rw [one,sub_self,zero_mul] at h
  exact (by exact_mod_cast pow_ne_zero 2 hs : ((s^2:ℝ):ℂ) ≠ 0) h.symm

theorem GoodFrequency.irrational_shift (hf : GoodFrequency τ s r) (ht : τ ≠ 0) (hs : s ≠ 0) :
    Irrational (shift τ s r / (2*π)) := by
  rintro ⟨q,hq⟩
  apply hf.nonresonant ht hs q.den_pos q.num
  rw [Rat.cast_def] at hq
  have hd : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  field_simp at hq
  linarith

end PlasmaLean.Circular.Construction.Flow
