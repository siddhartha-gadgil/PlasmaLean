/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFrequencyDecay

/-! # Fourier matrix decay from simultaneous translations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Frequency
open Set Filter Topology
open scoped RealInnerProductSpace

open Complex

def translate (ω : ℝ) (a : ℂ) (t : ℝ) : ℂ := exp (I * ω * t) * a

theorem iterated_translate (n : ℕ) (ω : ℝ) (a : ℂ) :
    iteratedDeriv n (translate ω a) = fun t => (I * ω)^n * translate ω a t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext t
    have dt : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 t := by
      simpa using (hasDerivAt_id' t).ofReal_comp
    have h := (((dt.const_mul (I * ω)).cexp).mul_const a).const_mul ((I * ω)^n)
    unfold translate
    rw [h.deriv]
    ring

theorem norm_iterated_translate (n : ℕ) (ω : ℝ) (a : ℂ) :
    ‖iteratedDeriv n (translate ω a) 0‖ = ‖a‖ * |ω|^n := by
  rw [iterated_translate]
  simp [translate,mul_comm]

/-- The largest of the two coordinate differences and one controls the
inhomogeneous frequency distance. Both derivative bounds use the same order. -/
theorem translation_decay (n : ℕ) (k l : ℤ × ℤ) (a : ℂ) {B : ℝ}
    (base : ‖a‖ ≤ B * min (R k 0) (R l 0))
    (dx : ‖iteratedDeriv n (translate ((k.1:ℝ)-l.1) a) 0‖ ≤ B * min (R k 0) (R l 0))
    (dy : ‖iteratedDeriv n (translate ((k.2:ℝ)-l.2) a) 0‖ ≤ B * min (R k 0) (R l 0)) :
    ‖a‖ * R k l ^ n ≤ (3^n * B) * min (R k 0) (R l 0) := by
  rw [norm_iterated_translate] at dx dy
  let x := |(k.1:ℝ)-l.1|
  let y := |(k.2:ℝ)-l.2|
  let m := max (max 1 x) y
  have mx : x ≤ m := (le_max_right _ _).trans (le_max_left _ _)
  have my : y ≤ m := le_max_right _ _
  have mo : 1 ≤ m := (le_max_left _ _).trans (le_max_left _ _)
  have dist : R k l ≤ 3*m := by
    change 1+x+y ≤ _
    linarith
  have bound : ‖a‖ * m^n ≤ B * min (R k 0) (R l 0) := by
    rcases max_choice (max 1 x) y with h | h
    · rcases max_choice 1 x with h' | h'
      · simp only [m,h,h',one_pow,mul_one]; exact base
      · rw [show m = x from h.trans h']; exact dx
    · rw [show m = y from h]; exact dy
  calc
    _ ≤ ‖a‖ * (3*m)^n := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans (one_le k l)) dist n) (norm_nonneg _)
    _ = 3^n * (‖a‖ * m^n) := by rw [mul_pow,mul_left_comm]
    _ ≤ 3^n * (B * min (R k 0) (R l 0)) := mul_le_mul_of_nonneg_left bound (by positivity)
    _ = _ := by rw [mul_assoc]

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Translate both arguments of a form linear in its first variable and
conjugate-linear in its second. Each mode transforms by a character. -/
def translatedPair (A : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ) (u v : E) (p q t : ℝ) : ℂ :=
  A (exp (I*p*t) • u) (exp (I*q*t) • v)

theorem translatedPair_eq (A : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ) (u v : E) (p q : ℝ) :
    translatedPair A u v p q = translate (p-q) (A u v) := by
  funext t
  unfold translatedPair translate
  rw [map_smul A]
  change exp (I*p*t) • A u (exp (I*q*t) • v) = _
  rw [map_smulₛₗ,smul_eq_mul,smul_eq_mul,← Complex.exp_conj,
    ← mul_assoc,← Complex.exp_add]
  simp only [map_mul,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_sub]
  ring_nf

theorem translatedPair_decay (n : ℕ) (k l : ℤ × ℤ) (A : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ)
    (u v : E) {B : ℝ} (base : ‖A u v‖ ≤ B * min (R k 0) (R l 0))
    (dx : ‖iteratedDeriv n (translatedPair A u v k.1 l.1) 0‖ ≤ B * min (R k 0) (R l 0))
    (dy : ‖iteratedDeriv n (translatedPair A u v k.2 l.2) 0‖ ≤ B * min (R k 0) (R l 0)) :
    ‖A u v‖ * R k l ^ n ≤ (3^n * B) * min (R k 0) (R l 0) := by
  rw [translatedPair_eq] at dx dy
  exact translation_decay n k l _ base dx dy

theorem real_translation_decay (n : ℕ) (k l : ℤ × ℤ) (a : ℝ) {B : ℝ}
    (base : |a| ≤ B * min (R k 0) (R l 0))
    (dx : ‖iteratedDeriv n (translate ((k.1:ℝ)-l.1) a) 0‖ ≤ B * min (R k 0) (R l 0))
    (dy : ‖iteratedDeriv n (translate ((k.2:ℝ)-l.2) a) 0‖ ≤ B * min (R k 0) (R l 0)) :
    |a| * R k l ^ n ≤ (3^n * B) * min (R k 0) (R l 0) := by
  simpa using translation_decay n k l a (B := B) (by simpa using base) dx dy

end PlasmaLean.Circular.Construction.Flow.Persist.Frequency
