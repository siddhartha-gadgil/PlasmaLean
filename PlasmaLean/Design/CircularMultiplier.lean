/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularLinearSeries

/-! # A uniform Fourier inverse with a constant real multiplier -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.CircleEquation
open Real

variable {τ s r μ : ℝ} {q : ℕ}

/-- For points on the unit circle, the exact squared distance to a real
multiplier is the scaled chord length squared plus the radial gap squared. -/
theorem multiplier_divisor (q : ℕ) (x : ℝ) (hμ : 1/4 ≤ μ) :
    ‖wave q x - 1‖ / 2 ≤ ‖wave q x - μ‖ := by
  have h := wave_norm q x
  have hw := Complex.sq_norm_sub_sq_re (wave q x)
  rw [h] at hw
  have eq : ‖wave q x - μ‖^2 = μ * ‖wave q x - 1‖^2 + (μ-1)^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im,sub_zero]
    linear_combination (μ-1)*hw
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [eq]
  nlinarith [mul_le_mul_of_nonneg_right hμ (sq_nonneg ‖wave q x - 1‖),sq_nonneg (μ-1)]

def multiplierResponse (τ s r μ : ℝ) (q : ℕ) : ℂ :=
  (s^2 : ℝ) / (wave q (shift τ s r) - μ)

theorem multiplier_bound (hf : GoodFrequency τ s r) (ht : τ ≠ 0) (hs : s ≠ 0)
    (hq : 0 < q) (hμ : 1/4 ≤ μ) :
    (wave q (shift τ s r)-μ) * multiplierResponse τ s r μ q = ((s^2 : ℝ) : ℂ) ∧
      ‖multiplierResponse τ s r μ q‖ ≤ 2 * cost τ q := by
  let d := wave q (shift τ s r) - μ
  have h := mul_le_mul_of_nonneg_left (multiplier_divisor q (shift τ s r) hμ)
    (by positivity : 0 ≤ (q:ℝ))
  have hd : s^2 * (|τ|/(4*π)) ≤ 2*(q:ℝ)*‖d‖ := by
    unfold d
    have h₀ : s^2 * (|τ|/(4*π)) ≤ (q:ℝ)*‖wave q (shift τ s r)-1‖ := hf.2 q hq
    linarith
  have pos : 0 < ‖d‖ :=
    pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hd) (by positivity)
  refine ⟨mul_div_cancel₀ _ (norm_pos_iff.mp pos),?_⟩
  change ‖((s^2 : ℝ) : ℂ) / d‖ ≤ _
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
    cost,← mul_div_assoc]
  exact (div_le_div_iff₀ pos (by positivity : 0 < |τ|/(4*π))).mpr hd

theorem multiplier_mode (hf : GoodFrequency τ s r) (ht : τ ≠ 0) (hs : s ≠ 0)
    (hq : 0 < q) (hμ : 1/4 ≤ μ) (w : ℂ) (x : ℝ) :
    (multiplierResponse τ s r μ q*w*wave q (x+shift τ s r)).re -
    μ*(multiplierResponse τ s r μ q*w*wave q x).re = s^2 * (w*wave q x).re := by
  have e := (multiplier_bound hf ht hs hq hμ).1
  rw [← Complex.re_ofReal_mul,← Complex.sub_re,wave_add,
    show multiplierResponse τ s r μ q*w*(wave q x*wave q (shift τ s r)) -
      μ*(multiplierResponse τ s r μ q*w*wave q x) =
      ((wave q (shift τ s r)-μ)*multiplierResponse τ s r μ q)*(w*wave q x) by ring,e,
    Complex.re_ofReal_mul]

/-- Invert all positive modes for real multipliers bounded below by one
quarter. The right hand side contains no constant mode, and the bound
does not depend on the multiplier or the launch scale. -/
theorem solve_multiplier (hf : GoodFrequency τ s r) (ht : τ ≠ 0) (hs : s ≠ 0)
    (hμ : 1/4 ≤ μ) (a : ℕ → ℂ) (ha : SummableWaves a)
    (hw : Summable fun i : ℕ => cost τ (i+1)*‖a (i+1)‖) :
    ∃ V : ℝ → ℝ, Continuous V ∧ Function.Periodic V (2*π) ∧ ∀ x,
      V (x+shift τ s r) - μ*V x = s^2*series a x ∧
      |V x| ≤ ∑' i : ℕ, 2*cost τ (i+1)*‖a (i+1)‖ := by
  let b := fun q => multiplierResponse τ s r μ q * a q
  have summ : Summable fun i : ℕ => 2*cost τ (i+1)*‖a (i+1)‖ := by
    simpa only [mul_assoc] using hw.mul_left 2
  have bound (i : ℕ) : ‖b (i+1)‖ ≤ 2*cost τ (i+1)*‖a (i+1)‖ := by
    unfold b
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (multiplier_bound hf ht hs (Nat.succ_pos i) hμ).2
      (norm_nonneg _)
  have hb : SummableWaves b := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) bound summ
  refine ⟨series b,hb.cont,series_period _,?_⟩
  intro x
  constructor
  · unfold series
    rw [← tsum_mul_left,← (hb.eval _).tsum_sub ((hb.eval _).mul_left μ),← ((ha.eval x).hasSum.mul_left (s^2)).tsum_eq]
    exact tsum_congr fun i => multiplier_mode hf ht hs (Nat.succ_pos i) hμ _ _
  · rw [← Real.norm_eq_abs,series]
    refine (norm_tsum_le_tsum_norm (hb.eval x).norm).trans
      (Summable.tsum_le_tsum ?_ (hb.eval x).norm summ)
    intro i
    rw [Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul,wave_norm,mul_one]
    exact bound i

end PlasmaLean.Circular.Construction.Flow.CircleEquation
