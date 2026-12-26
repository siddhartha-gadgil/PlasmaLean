/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSpectralInversion

/-! # Weighted convolution of Fourier coefficients -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Frequency
open Filter Topology


/-- The affine lattice weight is submultiplicative under addition of frequencies. -/
theorem radial_mul (k j : FaceMode) : R k 0 ≤ R j 0 * R (k-j) 0 := by
  have h (x y : ℝ) : |x| ≤ |y| + |x-y| := by
    simpa [add_sub_cancel] using abs_add_le y (x-y)
  have t : R k 0 ≤ R j 0 + R (k-j) 0 - 1 := by
    simp only [R,Prod.fst_zero,Prod.snd_zero,Int.cast_zero,sub_zero,Prod.fst_sub,
      Prod.snd_sub,Int.cast_sub]
    linarith [h k.1 j.1,h k.2 j.2]
  nlinarith [mul_nonneg (sub_nonneg.mpr (one_le j 0)) (sub_nonneg.mpr (one_le (k-j) 0))]

private theorem weighted_schwarz {ι : Type*} {A B : ι → ℝ} (p : ∀ i, 0 ≤ A i)
    (ha : Summable A) (hb : Summable (fun i => A i * (B i)^2)) :
    Summable (fun i => A i * B i) ∧
    (∑' i, A i * B i)^2 ≤ (∑' i, A i) * ∑' i, A i * (B i)^2 := by
  have sm : Summable (fun i => A i * B i) := by
    apply (ha.add hb).of_norm_bounded
    intro i
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (p i)]
    have h : |B i| ≤ 1 + B i ^ 2 := by nlinarith [sq_nonneg (|B i| - 1),sq_abs (B i)]
    simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left h (p i)
  refine ⟨sm,le_of_tendsto_of_tendsto (sm.hasSum.pow 2) (Tendsto.mul ha.hasSum hb.hasSum) ?_⟩
  filter_upwards with S
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun i _ => p i)
    (fun i _ => mul_nonneg (p i) (sq_nonneg _))
  intro i _
  exact le_of_eq (by ring)

private theorem convolution_sum {A B : FaceMode → ℝ} (pa : ∀ k, 0 ≤ A k)
    (ha : Summable A) (hb : Summable (fun k => B k ^ 2)) :
    Summable (fun p : FaceMode × FaceMode => A p.1 * B (p.2-p.1) ^ 2) := by
  apply (summable_prod_of_nonneg (fun p => mul_nonneg (pa p.1) (sq_nonneg _))).mpr
  constructor
  · intro j
    exact (hb.comp_injective (Equiv.subRight j).injective).mul_left (A j)
  · have e (j : FaceMode) : (∑' k, A j * B (k-j) ^ 2) = A j * ∑' l, B l ^ 2 := by
      rw [tsum_mul_left]
      exact congrArg (A j * ·) ((Equiv.subRight j).tsum_eq (fun l => B l ^ 2))
    simp_rw [e]
    exact ha.mul_right _

/-- Weighted Young inequality in summability form on the two-dimensional lattice.
The first input is absolutely summable after weighting and the second is square
summable after weighting. -/
theorem weighted_convolution {s : ℕ} {a b : FaceMode → ℂ}
    (ha : Summable (fun k => R k 0 ^ s * ‖a k‖))
    (hb : Summable (fun k => (R k 0 ^ s * ‖b k‖)^2)) :
    Summable (fun k => (R k 0 ^ s * ‖∑' j, a j * b (k-j)‖)^2) := by
  let A := fun k => R k 0 ^ s * ‖a k‖
  let B := fun k => R k 0 ^ s * ‖b k‖
  have pr (k : FaceMode) : 1 ≤ R k 0 ^ s := one_le_pow₀ (one_le _ _)
  have pa (k) : 0 ≤ A k := mul_nonneg (zero_le_one.trans (pr k)) (norm_nonneg _)
  have sm := (convolution_sum (B := B) pa ha hb).prod_symm
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ (sm.prod.mul_left (∑' j, A j))
  intro k
  obtain ⟨sum,ineq⟩ := weighted_schwarz (B := fun j => B (k-j)) pa ha (sm.prod_factor k)
  have h (j) : R k 0 ^ s * ‖a j * b (k-j)‖ ≤ A j * B (k-j) := by
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (zero_le_one.trans (one_le k 0)) (radial_mul k j) s)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans
    unfold A B
    exact le_of_eq (by ring)
  have sn : Summable (fun j => ‖a j * b (k-j)‖) := by
    exact sum.of_nonneg_of_le (fun _ => norm_nonneg _) fun j =>
      (le_mul_of_one_le_left (norm_nonneg _) (pr k)).trans (h j)
  apply le_trans _ ineq
  apply pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans (pr k)) (norm_nonneg _))
  apply (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm sn)
    (zero_le_one.trans (pr k))).trans
  rw [← tsum_mul_left]
  exact (sn.mul_left _).tsum_le_tsum h sum

end PlasmaLean.Circular.Construction.Flow.Persist.Frequency
