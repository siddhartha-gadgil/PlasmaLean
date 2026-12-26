/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFourierBounds
public import PlasmaLean.Design.CircularMovingFrequencyTranslation

/-! # Real trigonometric combinations of signed Fourier modes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology
open scoped RealInnerProductSpace




namespace Frequency

variable {ι : Type*} [Fintype ι]


def fold (k : ℤ × ℤ) : ℤ × ℤ := (|k.1|, |k.2|)

theorem fold_zero (k : ℤ × ℤ) : R (fold k) 0 = R k 0 := by
  simp [R,fold]

theorem fold_le (k l : ℤ × ℤ) : R (fold k) (fold l) ≤ R k l := by
  simp only [R,fold,Int.cast_abs]
  exact add_le_add (add_le_add le_rfl (abs_abs_sub_abs_le _ _)) (abs_abs_sub_abs_le _ _)

/-- Pass to real combinations, grouping signs of each angular frequency.
The coefficients include both changes of basis. -/
theorem folded_entry {n : ℕ} {k l : ℤ × ℤ} (p q : ι → ℤ × ℤ)
    (hp : ∀ j, fold (p j) = k) (hq : ∀ j, fold (q j) = l)
    (a v : ι → ℂ) {L B : ℝ} (pb : 0 ≤ B)
    (mass : (∑ j, ‖v j‖) ≤ L)
    (decay : ∀ j, ‖a j‖ * R (p j) (q j)^n ≤ B * min (R (p j) 0) (R (q j) 0)) :
    |(∑ j, v j * a j).re| * R k l^n ≤ L * B * min (R k 0) (R l 0) := by
  have r := one_le k l
  have rk := one_le k 0
  have rl := one_le l 0
  have h := (Complex.abs_re_le_norm _).trans (norm_sum_le (Finset.univ) (fun j => v j * a j))
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ R k l^n)).trans ?_
  rw [mul_assoc L]
  apply le_trans _ (mul_le_mul_of_nonneg_right mass (by positivity :
    0 ≤ B * min (R k 0) (R l 0)))
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [← hp j,← hq j,fold_zero,fold_zero]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by rw [hp,hq]; positivity)
    (fold_le _ _) _) (norm_nonneg _)).trans (decay j)

end Frequency
end PlasmaLean.Circular.Construction.Flow.Persist
