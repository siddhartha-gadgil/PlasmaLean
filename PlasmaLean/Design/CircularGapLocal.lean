/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapDefs

/-! # Local discarded length including the endpoint loss -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set MeasureTheory

theorem gap_local {a h γ : ℝ} {n j : ℕ} (hh : 0 < h) (hp : 0 < γ) (hg : γ ≤ 1)
    (hj : 0 < j) : volume (gap a h γ n j) ≤ ENNReal.ofReal (16 * γ / (j:ℝ)^n * (h + 1/j)) := by
  let r := γ / (j:ℝ)^n
  have jp : (0 : ℝ) < j := by exact_mod_cast hj
  have j1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have r1 : r ≤ 1 := div_le_one_of_le₀ (hg.trans (one_le_pow₀ j1)) (by positivity)
  let z := ⌊(j:ℝ)*a⌋
  let m := ⌊(j:ℝ)*h⌋₊
  have lower_m : (m:ℝ) ≤ j*h := Nat.floor_le (by positivity)
  have upper_m : (j:ℝ)*h < (m:ℝ) + 1 := Nat.lt_floor_add_one _
  let S := Finset.Icc (z - m - 3) (z + m + 3)
  let U (k : ℤ) := Ioo (((k:ℝ)-r)/j) (((k:ℝ)+r)/j)
  have cover : gap a h γ n j ⊆ ⋃ k ∈ S, U k := by
    rintro x ⟨hx,k,hk⟩
    have h₁ := abs_le.mp hx
    have h₂ := abs_lt.mp (show |(j:ℝ)*x-k| < r from hk)
    refine mem_iUnion₂.mpr ⟨k,?_,(div_lt_iff₀ jp).mpr (by linarith),
      (lt_div_iff₀ jp).mpr (by linarith)⟩
    have lower : (z:ℝ) ≤ (j:ℝ)*a := Int.floor_le _
    have upper : (j:ℝ)*a < (z:ℝ)+1 := Int.lt_floor_add_one _
    have p : (z:ℝ) - m - 3 ≤ (k:ℝ) := by nlinarith
    have q : (k:ℝ) ≤ (z:ℝ) + m + 3 := by nlinarith
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast p,by exact_mod_cast q⟩
  have card : (S.card : ℝ) ≤ 8*((j:ℝ)*h+1) := by
    have e : S.card = 2*m+7 := by unfold S; rw [Int.card_Icc]; omega
    rw [e]
    push_cast
    nlinarith
  have len (k : ℤ) : volume (U k) = ENNReal.ofReal (2*r/j) := by
    unfold U
    rw [Real.volume_Ioo]
    congr 1
    ring
  refine (measure_mono cover).trans ((measure_biUnion_finset_le S U).trans ?_)
  simp only [len,Finset.sum_const,nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (8*((j:ℝ)*h+1)) * (2*r/j) := by
      apply mul_le_mul_of_nonneg_right card
      unfold r
      positivity
    _ = _ := by unfold r; field_simp; ring

end PlasmaLean.Circular.CoilControl
