/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith

/-! # Finite trapping by a quadratic action peak and a loss budget -/

public section
namespace PlasmaLean.Circular

theorem iterate_peak {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : E → ℝ} {F : E → E} {c z : E} {m R δ : ℝ} (hm : 0 < m) (hr : 0 < R) (hd : 0 ≤ δ)
    (peak : ∀ x, ‖x-c‖ < R → m*‖x-c‖^2 ≤ J c-J x)
    (step : ∀ x, ‖x-c‖ < R/2 → ‖F x-c‖ < R ∧ J x-J (F x) ≤ δ)
    (start : ‖z-c‖ < R/2) (loss : J c-J z ≤ m*R^2/16)
    {n : ℕ} (budget : (n:ℝ)*δ ≤ m*R^2/16) :
    ‖F^[n] z-c‖ < R/2 ∧ J c-J (F^[n] z) ≤ J c-J z+n*δ := by
  induction n with
  | zero => simpa using start
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at budget
    obtain ⟨inside,prev⟩ := ih (by linarith)
    obtain ⟨outer,inc⟩ := step _ inside
    rw [Function.iterate_succ_apply',Nat.cast_succ,add_mul,one_mul]
    refine ⟨?_,by linarith⟩
    have bound := peak _ outer
    have pos : 0 < m*R^2 := mul_pos hm (sq_pos_of_pos hr)
    by_contra! far
    have big : (R/2)^2 ≤ ‖F (F^[n] z)-c‖^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left big hm.le]

end PlasmaLean.Circular
