/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFrequencyReal

/-! # Dual tests for the half-order energy of a finite Fourier sum -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Frequency

variable {ι : Type*} [Fintype ι]

def dualFirst (k : ι → ℤ × ℤ) (z : ι → ℝ) (i : ι) : ℝ :=
  (k i).1 * z i / R (k i) 0

def dualSecond (k : ι → ℤ × ℤ) (z : ι → ℝ) (i : ι) : ℝ :=
  (k i).2 * z i / R (k i) 0

private theorem radial_sq (k : ℤ × ℤ) :
    R k 0 ^ 2 ≤ 3 * (R k 0 + (k.1 : ℝ)^2 + (k.2 : ℝ)^2) := by
  have h := one_le k 0
  simp only [R,Prod.fst_zero,Prod.snd_zero,Int.cast_zero,sub_zero] at h ⊢
  nlinarith only [h, sq_abs (k.1 : ℝ), sq_abs (k.2 : ℝ),
    sq_nonneg (1 - |(k.1 : ℝ)|), sq_nonneg (1 - |(k.2 : ℝ)|),
    sq_nonneg (|(k.1 : ℝ)| - |(k.2 : ℝ)|)]

theorem dual_lower (k : ι → ℤ × ℤ) (z : ι → ℝ) :
    ∑ i, R (k i) 0 * z i ^ 2 ≤ 3 * ((∑ i, z i ^ 2) +
      (∑ i, (k i).1 * z i * dualFirst k z i) +
      (∑ i, (k i).2 * z i * dualSecond k z i)) := by
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have p : 0 < R (k i) 0 := zero_lt_one.trans_le (one_le _ _)
  unfold dualFirst dualSecond
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right (radial_sq (k i)) (sq_nonneg (z i))]

private theorem dual_upper (a : ι → ℝ) (k : ι → ℤ × ℤ) (z : ι → ℝ)
    (h : ∀ i, |a i| ≤ R (k i) 0) :
    ∑ i, R (k i) 0 * (a i * z i / R (k i) 0)^2 ≤ ∑ i, R (k i) 0 * z i ^ 2 := by
  refine Finset.sum_le_sum fun i _ => ?_
  have p : 0 < R (k i) 0 := zero_lt_one.trans_le (one_le _ _)
  have b := pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  rw [sq_abs] at b
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right b (sq_nonneg (z i))]

theorem dualFirst_bound (k : ι → ℤ × ℤ) (z : ι → ℝ) :
    ∑ i, R (k i) 0 * (dualFirst k z i)^2 ≤ ∑ i, R (k i) 0 * z i ^ 2 := by
  apply dual_upper (fun i => (k i).1)
  intro i
  simp only [R,Prod.fst_zero,Prod.snd_zero,Int.cast_zero,sub_zero]
  linarith [abs_nonneg ((k i).2 : ℝ)]

theorem dualSecond_bound (k : ι → ℤ × ℤ) (z : ι → ℝ) :
    ∑ i, R (k i) 0 * (dualSecond k z i)^2 ≤ ∑ i, R (k i) 0 * z i ^ 2 := by
  apply dual_upper (fun i => (k i).2)
  intro i
  simp only [R,Prod.fst_zero,Prod.snd_zero,Int.cast_zero,sub_zero]
  linarith [abs_nonneg ((k i).1 : ℝ)]

end PlasmaLean.Circular.Construction.Flow.Persist.Frequency
