/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJetProjection

/-! # Derivative bounds for the two scalar forcing terms -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.CircleEquation



open PolynomialField Vacuum Design.RationalStellarator Real Rotation

theorem forcing_jet (n : ℕ) (M : ℝ) (hm : 1 ≤ M) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ {τ s r c Ω d A : ℝ} {E : Plane → Plane} {Y W : ℝ → Plane}
      {g : ℝ → ℝ}, 1 ≤ d → s ≠ 0 → Ω = shift τ s r →
      Jet n 0 d M (fun x => (W (x+Ω)).1⁻¹) →
      Jet n 0 d M (fun x => slope (W (x+Ω))) →
      Jet n 0 d M (fun x => (g (x+Ω))⁻¹) →
      Jet n 0 d A (fun x => (rescaledDefect τ s r c E Y x).1) →
      Jet n 0 d A (fun x => (rescaledDefect τ s r c E Y x).2) →
      Jet n 0 d (H*A) (normalRhs τ s Ω c E (embed r Y) W g) ∧
      Jet n 0 d (H*A) (angleRhs τ s Ω c E (embed r Y) W) := by
  let H := (2:ℝ)^n * (1+2^n*M) * M
  have hm0 : 0 ≤ M := by linarith
  have low : (2:ℝ)^n * M ≤ H := by
    unfold H
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (by positivity))) hm0
  refine ⟨H,(one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hm).trans low,?_⟩
  intro τ s r c Ω d A E Y W g hd hs hΩ hw hp hg h₁ h₂
  subst Ω
  constructor
  · convert ((h₂.sub (hp.mul h₁ hd)).mul hg hd) using 1
    · unfold H; ring
    · funext x
      simp only [normalRhs,defect_eq_scaled hs,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      rw [mul_left_comm _ (s^2),← mul_sub,mul_div_mul_left _ _ (pow_ne_zero 2 hs),
        div_eq_mul_inv]
  · convert (h₁.mul hw hd).weaken hd le_rfl
      (show 2^n*A*M ≤ H*A by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right low h₁.nonneg)
      using 1
    funext x
    simp only [angleRhs,defect_eq_scaled hs,Prod.smul_fst,smul_eq_mul]
    rw [mul_div_mul_left _ _ (pow_ne_zero 2 hs),div_eq_mul_inv]

end PlasmaLean.Circular.Construction.Flow.CircleEquation
