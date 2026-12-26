/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSpectralConvolution

/-! # Weighted convolution of Fourier coefficients -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Frequency
open Filter Topology


/-- A power weight can be assigned to either convolution factor. -/
theorem radial_split (s : ℕ) (k j : FaceMode) :
    R k 0 ^ s ≤ 2^s * (R j 0 ^ s + R (k-j) 0 ^ s) := by
  have h (x y : ℝ) : |x| ≤ |y| + |x-y| := by
    simpa [add_sub_cancel] using abs_add_le y (x-y)
  have t : R k 0 ≤ R j 0 + R (k-j) 0 := by
    simp only [R,Prod.fst_zero,Prod.snd_zero,Int.cast_zero,sub_zero,Prod.fst_sub,
      Prod.snd_sub,Int.cast_sub]
    linarith [h k.1 j.1,h k.2 j.2]
  have p (l : FaceMode) : 0 ≤ R l 0 := zero_le_one.trans (one_le _ _)
  rcases le_total (R j 0) (R (k-j) 0) with e|e
  · apply (pow_le_pow_left₀ (p k) (show R k 0 ≤ 2 * R (k-j) 0 by linarith) s).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg (p _) _)) (by positivity)
  · apply (pow_le_pow_left₀ (p k) (show R k 0 ≤ 2 * R j 0 by linarith) s).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg (p _) _)) (by positivity)

private theorem real_young {A B : FaceMode → ℝ}
    (pa : ∀ k, 0 ≤ A k) (pb : ∀ k, 0 ≤ B k)
    (sa : Summable A) (sb : Summable (fun k => (B k)^2)) :
    (∀ k, Summable (fun j => A j * B (k-j))) ∧
      Summable (fun k => (∑' j, A j * B (k-j))^2) := by
  constructor
  · intro k
    have bound (j) : B (k-j) ≤ 1 + ∑' l, B l ^ 2 := by
      have h := sb.le_tsum (k-j) (fun i _ => sq_nonneg _)
      nlinarith [sq_nonneg (B (k-j) - 1)]
    exact (sa.mul_right (1 + ∑' l, B l ^ 2)).of_nonneg_of_le
      (fun j => mul_nonneg (pa j) (pb _)) (fun j => mul_le_mul_of_nonneg_left (bound j) (pa j))
  have e := weighted_convolution (s := 0) (a := fun k => (A k : ℂ))
    (b := fun k => (B k : ℂ))
    (by simpa only [pow_zero,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pa _)] using sa)
    (by simpa only [pow_zero,one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs] using sb)
  simpa only [pow_zero,one_mul,← Complex.ofReal_mul,← Complex.ofReal_tsum,Complex.norm_real,
    Real.norm_eq_abs,sq_abs] using e

/-- Weighted square summability of the convolution when both sequences are
absolutely summable. No lower bound on the weight exponent is needed here. -/
theorem algebra_convolution {s : ℕ} {a b : FaceMode → ℂ}
    (ha : Summable (fun k => (R k 0 ^ s * ‖a k‖)^2))
    (hb : Summable (fun k => (R k 0 ^ s * ‖b k‖)^2))
    (sa : Summable (fun k => ‖a k‖)) (sb : Summable (fun k => ‖b k‖)) :
    Summable (fun k => (R k 0 ^ s * ‖∑' j, a j * b (k-j)‖)^2) := by
  let A := fun k => R k 0 ^ s * ‖a k‖
  let B := fun k => R k 0 ^ s * ‖b k‖
  have pr (k) : 1 ≤ R k 0 ^ s := one_le_pow₀ (one_le _ _)
  have pa (k) : 0 ≤ A k := mul_nonneg (zero_le_one.trans (pr _)) (norm_nonneg _)
  have pb (k) : 0 ≤ B k := mul_nonneg (zero_le_one.trans (pr _)) (norm_nonneg _)
  obtain ⟨u,us⟩ := real_young (fun k => norm_nonneg (a k)) pb sa hb
  obtain ⟨v,vs⟩ := real_young (fun k => norm_nonneg (b k)) pa sb ha
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _
    ((us.add vs).mul_left (2 * ((2:ℝ)^s)^2))
  intro k
  let U := fun j => ‖a j‖ * B (k-j)
  let V := fun j => ‖b j‖ * A (k-j)
  let W := fun j => ‖b (k-j)‖ * A j
  have v' : Summable W := by
    simpa only [Function.comp_def,Equiv.subLeft_apply,sub_sub_cancel] using
      (v k).comp_injective (Equiv.subLeft k).injective
  have e : (∑' j, W j) = ∑' j, V j := by
    simpa only [V,Equiv.subLeft_apply,sub_sub_cancel] using (Equiv.subLeft k).tsum_eq V
  have h (j) : R k 0 ^ s * ‖a j * b (k-j)‖ ≤ 2^s * (U j + W j) := by
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_right (radial_split s k j)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans
    unfold U W A B
    exact le_of_eq (by ring)
  have maj : Summable (fun j => (2:ℝ)^s * (U j + W j)) := ((u k).add v').mul_left _
  have sn : Summable (fun j => ‖a j * b (k-j)‖) := maj.of_nonneg_of_le
    (fun _ => norm_nonneg _) fun j =>
      (le_mul_of_one_le_left (norm_nonneg _) (pr k)).trans (h j)
  have bd : R k 0 ^ s * ‖∑' j, a j * b (k-j)‖ ≤ 2^s * ((∑' j, U j) + ∑' j, V j) := by
    apply (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm sn)
      (zero_le_one.trans (pr k))).trans
    rw [← e,← (show Summable U from u k).tsum_add v',← tsum_mul_left,← tsum_mul_left]
    exact (sn.mul_left _).tsum_le_tsum h maj
  apply (pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans (pr k)) (norm_nonneg _)) bd 2).trans
  change _ ≤ 2 * ((2:ℝ)^s)^2 * ((∑' j, U j)^2 + (∑' j, V j)^2)
  nlinarith only [sq_nonneg ((2:ℝ)^s * ((∑' j, U j) - ∑' j, V j))]

/-- The fourth-power majorant suffices for absolute convergence on the lattice. -/
theorem norm_summable_of_weight {s : ℕ} (hs : 4 ≤ s) {a : FaceMode → ℂ}
    (ha : Summable (fun k => (R k 0 ^ s * ‖a k‖)^2)) : Summable (fun k => ‖a k‖) := by
  let M := 1 + ∑' l, (R l 0 ^ s * ‖a l‖)^2
  apply (tail_summable.mul_right M).of_nonneg_of_le (fun _ => norm_nonneg _) _
  intro k
  have h := ha.le_tsum k (fun i _ => sq_nonneg _)
  have bd : R k 0 ^ s * ‖a k‖ ≤ M := by
    unfold M
    nlinarith [sq_nonneg (R k 0 ^ s * ‖a k‖ - 1)]
  rw [one_div,← div_eq_inv_mul,le_div_iff₀ (pow_pos (zero_lt_one.trans_le (one_le k 0)) _),mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le k 0) hs) (norm_nonneg _)).trans bd

/-- The order-four and higher spaces are closed under convolution. -/
theorem algebra_convolution_four {s : ℕ} (hs : 4 ≤ s) {a b : FaceMode → ℂ}
    (ha : Summable (fun k => (R k 0 ^ s * ‖a k‖)^2))
    (hb : Summable (fun k => (R k 0 ^ s * ‖b k‖)^2)) :
    Summable (fun k => (R k 0 ^ s * ‖∑' j, a j * b (k-j)‖)^2) :=
  algebra_convolution ha hb (norm_summable_of_weight hs ha) (norm_summable_of_weight hs hb)

end PlasmaLean.Circular.Construction.Flow.Persist.Frequency
