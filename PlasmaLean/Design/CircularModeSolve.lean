/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularModeMajor

/-! # Fourier inversion on retained frequencies -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton

/-- Fourier solution operator with the constant mode set to zero. -/
def invert (ω : ℝ) (a : Mode → ℂ) (k : Mode) := a k / phaseK k ((ω:ℂ),1)

variable {ω γ A s : ℝ} {a : Mode → ℂ}

theorem phase_divisor (hp : 0 < γ) (hg : γ ≤ 1) (hw : ω ∈ retained γ 3)
    (k : Mode) (hk : k ≠ 0) :
    γ ≤ ‖phaseK k ((ω:ℂ),1)‖ * lengthK k ^ 3 ∧ 0 < ‖phaseK k ((ω:ℂ),1)‖ := by
  have eq : phaseK k ((ω:ℂ),1) = Complex.I * ((ω * (k.1:ℝ) + k.2 : ℝ) : ℂ) := by
    rw [phaseK_apply]
    push_cast
    ring
  have le : γ ≤ ‖phaseK k ((ω:ℂ),1)‖ * lengthK k ^ 3 := by
    rw [eq, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mode_divisor hp hg hw k hk
  refine ⟨le, lt_of_le_of_ne (norm_nonneg _) ?_⟩
  intro h
  rw [← h, zero_mul] at le
  exact hp.not_ge le

theorem invert_decay (hp : 0 < γ) (hg : γ ≤ 1) (hw : ω ∈ retained γ 3)
    (ha : 0 ≤ A) (h : Decay a A s 0) : Decay (invert ω a) (A/γ) s 3 := by
  intro k
  by_cases hk : k = 0
  · subst k
    simp [invert, phaseK_apply, lengthK]
  obtain ⟨le,pos⟩ := phase_divisor hp hg hw k hk
  rw [invert, norm_div, div_le_iff₀ pos]
  refine (h k).trans ?_
  rw [pow_zero, mul_one]
  calc
    _ = (A/γ * Real.exp (-(s*lengthK k))) * γ := by field_simp
    _ ≤ (A/γ * Real.exp (-(s*lengthK k))) * (‖phaseK k ((ω:ℂ),1)‖ * lengthK k ^ 3) :=
      mul_le_mul_of_nonneg_left le (by positivity)
    _ = _ := by ring

theorem invert_eq (hp : 0 < γ) (hg : γ ≤ 1) (hw : ω ∈ retained γ 3)
    (hz : a 0 = 0) (k : Mode) : invert ω a k * phaseK k ((ω:ℂ),1) = a k := by
  by_cases hk : k = 0
  · simp [hk, invert, hz]
  exact div_mul_cancel₀ _ (norm_pos_iff.mp (phase_divisor hp hg hw k hk).2)

end PlasmaLean.Circular.CoilControl.Newton
