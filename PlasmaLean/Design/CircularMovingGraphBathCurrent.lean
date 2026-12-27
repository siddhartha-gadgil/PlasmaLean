/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A current estimate for thermal diffusion with an absorbing wall -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath

open MeasureTheory
open scoped RealInnerProductSpace

variable {Ω E : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem quadratic {a b c : ℝ} (pa : 0 ≤ a) (pc : 0 ≤ c) (h : b^2 ≤ a*c)
    (t : ℝ) : 0 ≤ a*(t*t) + 2*b*t + c := by
  have r := mul_le_mul_of_nonneg_right h (sq_nonneg t)
  have p := le_of_sq_le_sq (a := -(2*b*t)) (b := a*(t*t)+c)
    (by nlinarith only [r,sq_nonneg (a*t^2-c)]) (by nlinarith [mul_nonneg pa (sq_nonneg t)])
  linarith

/-- Integrated Cauchy inequality, including zero density or zero total dissipation. -/
theorem fisher_sq {n D f : Ω → ℝ} (hn : Integrable n μ) (hD : Integrable D μ)
    (pn : ∀ᵐ x ∂μ, 0 ≤ n x) (pD : ∀ᵐ x ∂μ, 0 ≤ D x)
    (fish : ∀ᵐ x ∂μ, f x ^ 2 ≤ n x * D x) :
    (∫ x, f x ∂μ)^2 ≤ (∫ x, n x ∂μ) * (∫ x, D x ∂μ) := by
  by_cases hf : Integrable f μ
  · have h (t : ℝ) : 0 ≤ (∫ x, n x ∂μ)*(t*t) + 2*(∫ x, f x ∂μ)*t + (∫ x, D x ∂μ) := by
      rw [← integral_mul_const,← integral_const_mul,← integral_mul_const,
        ← integral_add (hn.mul_const _) ((hf.const_mul _).mul_const _),
        ← integral_add (f := fun x => n x * (t*t) + 2 * f x * t)
          ((hn.mul_const _).add ((hf.const_mul _).mul_const _)) hD]
      apply integral_nonneg_of_ae
      filter_upwards [pn,pD,fish] with x a b c
      exact quadratic a b c t
    have hh := discrim_le_zero h
    unfold discrim at hh
    linarith
  rw [integral_undef hf,zero_pow (by norm_num : 2 ≠ 0)]
  exact mul_nonneg (integral_nonneg_of_ae pn) (integral_nonneg_of_ae pD)

/-- Measurable currents satisfying the pointwise Fisher estimate are integrable
against the cutoff, so their signed integral is well defined. -/
theorem current_integrable {n D : Ω → ℝ} {g j : Ω → E} {d : ℝ}
    (hn : Integrable n μ) (hD : Integrable D μ)
    (pn : ∀ᵐ x ∂μ, 0 ≤ n x) (pD : ∀ᵐ x ∂μ, 0 ≤ D x)
    (bd : ∀ᵐ x ∂μ, ‖g x‖ ≤ d⁻¹)
    (fish : ∀ᵐ x ∂μ, ⟪g x,j x⟫^2 ≤ ‖g x‖^2 * n x * D x)
    (meas : AEStronglyMeasurable (fun x => ⟪g x,j x⟫) μ) :
    Integrable (fun x => ⟪g x,j x⟫) μ := by
  refine (((hn.const_mul ((d⁻¹)^2)).add hD).div_const 2).mono' meas ?_
  filter_upwards [pn,pD,bd,fish] with x a b c h
  have hh := h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) c 2) a) b)
  change ‖⟪g x,j x⟫‖ ≤ ((d⁻¹)^2 * n x + D x) / 2
  rw [Real.norm_eq_abs,abs_le]
  have z := quadratic (mul_nonneg (sq_nonneg _) a) b hh
  constructor
  · linarith only [z 1]
  · linarith only [z (-1)]

/-- The underlying measure may include time, position and a sum over species.
The Fisher density absorbs fixed species-dependent mobility factors. -/
theorem current_sq {n D : Ω → ℝ} {g j : Ω → E} {d : ℝ}
    (pd : 0 < d) (hn : Integrable n μ) (hD : Integrable D μ)
    (pn : ∀ᵐ x ∂μ, 0 ≤ n x) (pD : ∀ᵐ x ∂μ, 0 ≤ D x)
    (bd : ∀ᵐ x ∂μ, ‖g x‖ ≤ d⁻¹)
    (fish : ∀ᵐ x ∂μ, ⟪g x,j x⟫^2 ≤ ‖g x‖^2 * n x * D x) :
    (∫ x, ⟪g x,j x⟫ ∂μ)^2 ≤ (d^2)⁻¹ * (∫ x, n x ∂μ) * (∫ x, D x ∂μ) := by
  rw [← integral_const_mul (d^2)⁻¹]
  refine fisher_sq (hn.const_mul _) hD ?_ pD ?_
  · filter_upwards [pn] with x a
    exact mul_nonneg (by positivity) a
  filter_upwards [pn,pD,bd,fish] with x a b c h
  rw [← inv_pow]
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) c 2) a) b)

/-- For a cutoff of width αL on a pulse of duration proportional to L,
the integrated mass N grows at most as L⁴. The loss and Fisher cost D
are normalized by L³. The cutoff particle number changes by the signed
current integral I, and the initial boundary layer bounds omitted mass. -/
theorem cutoff_loss {α L C N F D I initial final lost : ℝ}
    (pα : 0 < α) (pl : 0 < L) (pc : 0 ≤ C)
    (mass : N ≤ C*L^4) (fisher : F ≤ D*L^3) (pf : 0 ≤ F)
    (flux : I^2 ≤ ((α*L)^2)⁻¹*N*F)
    (balance : initial-final = -I)
    (layer : lost*L^3 ≤ C*α*L^3 + initial-final) :
    ∃ R : ℝ, 0 ≤ R ∧ lost ≤ C*α+R ∧ R^2 ≤ C*D/(α^2*L) := by
  refine ⟨|I|/L^3,by positivity,?_,?_⟩
  · rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    linarith only [layer,balance,neg_le_abs I]
  rw [div_pow,sq_abs]
  calc
    _ ≤ (((α*L)^2)⁻¹*(C*L^4)*(D*L^3))/(L^3)^2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact flux.trans (mul_le_mul (mul_le_mul_of_nonneg_left mass (by positivity))
        fisher pf (by positivity))
    _ = _ := by field_simp

end PlasmaLean.Circular.Construction.Flow.Persist.Bath
