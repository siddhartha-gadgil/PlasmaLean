/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGoodFrequency

/-! # Inverting the linearized translated-graph equation mode by mode -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace CircleEquation

def shift (τ s r : ℝ) := omega*(2*π) + s^2*(τ*r)

def wave (q : ℕ) (x : ℝ) : ℂ := Complex.exp (((q*x : ℝ) : ℂ)*Complex.I)

def response (τ s r : ℝ) (q : ℕ) : ℂ :=
  (s^2 : ℝ) / (wave q (shift τ s r) - 1)

def cost (τ : ℝ) (q : ℕ) := (q:ℝ) / (|τ|/(4*π))

variable {τ s r : ℝ} {q : ℕ}

theorem wave_norm (q : ℕ) (x : ℝ) : ‖wave q x‖ = 1 := by
  simp [wave,Complex.norm_exp]

theorem wave_add (q : ℕ) (x y : ℝ) : wave q (x+y) = wave q x * wave q y := by
  simp only [wave,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem response_bound (hf : GoodFrequency τ s r) (ht : τ ≠ 0) (hs : s ≠ 0) (hq : 0 < q) :
    (wave q (shift τ s r)-1) * response τ s r q = ((s^2 : ℝ) : ℂ) ∧
      ‖response τ s r q‖ ≤ cost τ q := by
  let d := wave q (shift τ s r)-1
  have hd : s^2 * (|τ|/(4*π)) ≤ (q:ℝ)*‖d‖ := hf.2 q hq
  have pos : 0 < ‖d‖ :=
    pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hd) (by positivity)
  refine ⟨mul_div_cancel₀ _ (norm_pos_iff.mp pos),?_⟩
  change ‖((s^2 : ℝ) : ℂ) / d‖ ≤ _
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact (div_le_div_iff₀ pos (by positivity : 0 < |τ|/(4*π))).mpr hd

def vertical (τ s r : ℝ) (b : ℕ → ℂ) (q : ℕ) := response τ s r q * b q

def horizontal (τ s r : ℝ) (a b : ℕ → ℂ) (q : ℕ) :=
  response τ s r q * (a q + τ * vertical τ s r b q)

/-- The powers of the inverse scale cancel. The price of two inversions
is quadratic growth in the frequency index. -/
theorem mode_bounds (hf : GoodFrequency τ s r) (ht : τ ≠ 0) (hs : s ≠ 0) (hq : 0 < q)
    (a b : ℕ → ℂ) :
    ‖vertical τ s r b q‖ ≤ cost τ q * ‖b q‖ ∧
    ‖horizontal τ s r a b q‖ ≤ cost τ q * (‖a q‖ + |τ| * (cost τ q * ‖b q‖)) := by
  have h := (response_bound hf ht hs hq).2
  have v : ‖vertical τ s r b q‖ ≤ cost τ q * ‖b q‖ := by
    rw [vertical,norm_mul]; exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  refine ⟨v,?_⟩
  rw [horizontal,norm_mul]
  apply mul_le_mul h _ (norm_nonneg _) ((norm_nonneg _).trans h)
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left v (abs_nonneg _))

theorem mode_eq (hf : GoodFrequency τ s r) (ht : τ ≠ 0) (hs : s ≠ 0) (hq : 0 < q)
    (w : ℂ) (x : ℝ) :
    (response τ s r q*w*wave q (x+shift τ s r)).re -
    (response τ s r q*w*wave q x).re = s^2 * (w*wave q x).re := by
  have e := (response_bound hf ht hs hq).1
  rw [← Complex.sub_re,wave_add,
    show response τ s r q*w*(wave q x*wave q (shift τ s r)) - response τ s r q*w*wave q x =
      ((wave q (shift τ s r)-1)*response τ s r q)*(w*wave q x) by ring,e]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

end CircleEquation
end PlasmaLean.Circular.Construction.Flow
