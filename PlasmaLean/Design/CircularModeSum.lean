/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapDefs


/-! # Summing Fourier weights over the integer lattice -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Real

theorem mode_sum_one {σ : ℝ} (hs : 0 < σ) :
    HasSum (fun k : ℤ => exp (-(σ*|(k:ℝ)|))) ((exp σ + 1)/(exp σ - 1)) := by
  have geo := hasSum_geometric_of_lt_one (exp_pos (-σ)).le (exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))
  have h : 1 < exp σ := one_lt_exp_iff.mpr hs
  have eq : (exp σ + 1)/(exp σ - 1) =
      (1 - exp (-σ))⁻¹ + (1 - exp (-σ))⁻¹ * exp (-σ) := by
    rw [exp_neg]
    have he := exp_pos σ
    have hp := sub_pos.mpr h
    field_simp
  rw [eq]
  apply HasSum.of_nat_of_neg_add_one
  · apply geo.congr_fun
    intro n
    simp only [Int.cast_natCast, Nat.abs_cast, ← exp_natCast_mul]
    congr 1
    ring
  · apply (geo.mul_right (exp (-σ))).congr_fun
    intro n
    simp only [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, abs_neg,
      abs_of_nonneg (show (0:ℝ) ≤ n + 1 by positivity), ← exp_natCast_mul, ← exp_add]
    congr 1
    ring

theorem mode_sum {σ : ℝ} (hs : 0 < σ) (hu : σ ≤ 1) :
    Summable (fun k : ℤ × ℤ => exp (-(σ*(|(k.1:ℝ)|+|(k.2:ℝ)|)))) ∧
    (∑' k : ℤ × ℤ, exp (-(σ*(|(k.1:ℝ)|+|(k.2:ℝ)|)))) ≤ 9/σ^2 := by
  have one := mode_sum_one hs
  have nn : 0 ≤ (fun k : ℤ => exp (-(σ*|(k:ℝ)|))) := fun _ => (exp_pos _).le
  have two := one.mul one (one.summable.mul_of_nonneg one.summable nn nn)
  have both : HasSum (fun k : ℤ × ℤ => exp (-(σ*(|(k.1:ℝ)|+|(k.2:ℝ)|))))
      (((exp σ + 1)/(exp σ - 1))^2) := by
    rw [sq]
    apply two.congr_fun
    intro k
    rw [mul_add,neg_add,exp_add]
  refine ⟨both.summable, both.tsum_eq.le.trans ?_⟩
  have he : σ ≤ exp σ - 1 := by linarith [add_one_le_exp σ]
  have hp := hs.trans_le he
  have h : (exp σ + 1)/(exp σ - 1) ≤ 3/σ := by
    apply (div_le_div_iff₀ hp hs).mpr
    nlinarith [mul_le_mul_of_nonneg_right hu hp.le]
  exact (pow_le_pow_left₀ (by positivity) h 2).trans (by rw [div_pow]; norm_num)

end PlasmaLean.Circular.CoilControl.Newton
