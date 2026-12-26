/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.PSeries
public import PlasmaLean.Design.CircularMovingDerivativeEquilibrium

/-! # Uniform summation of the fourth-power Fourier tail on the two-torus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Frequency

def R (k l : ℤ × ℤ) : ℝ := 1 + |(k.1 : ℝ) - l.1| + |(k.2 : ℝ) - l.2|

theorem one_le (k l : ℤ × ℤ) : 1 ≤ R k l :=
  le_trans (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_right (abs_nonneg _))

theorem symm (k l : ℤ × ℤ) : R k l = R l k := by
  unfold R
  rw [abs_sub_comm (k.1 : ℝ),abs_sub_comm (k.2 : ℝ)]

theorem diff_le (k l : ℤ × ℤ) : |R k 0 - R l 0| ≤ R k l := by
  have a := abs_sub_abs_le_abs_sub (k.1 : ℝ) l.1
  have b := abs_sub_abs_le_abs_sub (k.2 : ℝ) l.2
  have c := abs_sub_abs_le_abs_sub (l.1 : ℝ) k.1
  have d := abs_sub_abs_le_abs_sub (l.2 : ℝ) k.2
  rw [abs_sub_comm (l.1 : ℝ)] at c
  rw [abs_sub_comm (l.2 : ℝ)] at d
  simp only [R,Prod.fst_zero,Prod.snd_zero,Int.cast_zero,sub_zero]
  rw [abs_le]
  constructor <;> linarith

private def weight (n : ℤ) : ℝ := 1 / (1 + |(n : ℝ)|)^2

private theorem summable_weight : Summable weight := by
  have h : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)^2) := by
    simpa using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  apply Summable.of_nat_of_neg
  · simpa [weight,add_comm] using h
  · simpa [weight,add_comm] using h

theorem sum_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ k (S : Finset (ℤ × ℤ)), ∑ l ∈ S, 1 / R k l ^ 4 ≤ C := by
  have nn : 0 ≤ weight := fun n => by change 0 ≤ 1 / (1 + |(n : ℝ)|)^2; positivity
  have sm := summable_weight.mul_of_nonneg summable_weight nn nn
  let f (p : ℤ × ℤ) := weight p.1 * weight p.2
  have pn (p) : 0 ≤ f p := mul_nonneg (nn _) (nn _)
  refine ⟨∑' p, f p,tsum_nonneg pn,fun k S => ?_⟩
  let shift := fun l : ℤ × ℤ => k - l
  have inj : Function.Injective shift := fun _ _ h => sub_right_injective h
  refine le_trans ?_ (sm.sum_le_tsum (S.image shift) (fun p _ => pn p))
  rw [Finset.sum_image inj.injOn]
  apply Finset.sum_le_sum
  intro l _
  simp only [f,weight,shift,Prod.fst_sub,Prod.snd_sub,Int.cast_sub]
  rw [div_mul_div_comm,one_mul]
  apply one_div_le_one_div_of_le (by positivity)
  have a : 1 + |(k.1 : ℝ)-l.1| ≤ R k l := le_add_of_nonneg_right (abs_nonneg _)
  have b : 1 + |(k.2 : ℝ)-l.2| ≤ R k l := by unfold R; linarith [abs_nonneg ((k.1:ℝ)-l.1)]
  rw [show R k l ^ 4 = R k l ^ 2 * R k l ^ 2 by ring]
  gcongr

end PlasmaLean.Circular.Construction.Flow.Persist.Frequency
