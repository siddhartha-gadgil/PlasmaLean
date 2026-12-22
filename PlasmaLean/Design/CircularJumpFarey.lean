/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJumpFareySpacing

/-! # Local measure bound for one dyadic block of denominators -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set MeasureTheory

theorem block_bound {a h γ : ℝ} {N : ℕ} (hh : 0 < h) (hp : 0 < γ) (hg : γ ≤ 1)
    (hn : 0 < N) : volume (⋃ j ∈ Set.Ico N (2*N), gap a h γ 3 j) ≤
      ENNReal.ofReal (128*γ*(h/(N:ℝ)^2+1/(N:ℝ)^4)) := by
  let D := 4*(N:ℝ)^2
  let r := γ/(N:ℝ)^4
  have np : (0:ℝ) < N := by exact_mod_cast hn
  have n1 : (1:ℝ) ≤ N := by exact_mod_cast hn
  have dp : 0 < D := by unfold D; positivity
  have rp : 0 < r := by unfold r; positivity
  have dr : D*r ≤ 4 := by
    rw [show D*r = 4*(γ/(N:ℝ)^2) by unfold D r; field_simp]
    exact mul_le_of_le_one_right (by norm_num) (div_le_one_of_le₀
      (hg.trans (one_le_pow₀ n1)) (by positivity))
  let m := ⌊D*h⌋₊
  have lower : (m:ℝ) ≤ D*h := Nat.floor_le (by positivity)
  have upper : D*h < (m:ℝ) + 1 := Nat.lt_floor_add_one _
  let S := Finset.Icc (-(m:ℤ) - 6) ((m:ℤ) + 6)
  let P := fun i : ℤ => ∃ j ∈ Ico N (2*N), ∃ k : ℤ, ⌊D*((k:ℝ)/j-a)⌋ = i
  have rep (i : ℤ) (hi : P i) : ∃ y : ℝ, ∀ j ∈ Ico N (2*N), ∀ k : ℤ,
      ⌊D*((k:ℝ)/j-a)⌋ = i → (k:ℝ)/j = y := by
    obtain ⟨l,hl,u,e⟩ := hi
    exact ⟨(u:ℝ)/l,fun j hj k f => farey_spacing hj hl hn k u a (f.trans e.symm)⟩
  choose! Y hy using rep
  let U := fun i : ℤ => Ioo (Y i-r) (Y i+r)
  have cover : (⋃ j ∈ Ico N (2*N), gap a h γ 3 j) ⊆ ⋃ i ∈ S, U i := by
    intro x e
    obtain ⟨j,hj,hx,k,hk⟩ := mem_iUnion₂.mp e
    have jp : (0:ℝ) < j := by exact_mod_cast hn.trans_le hj.1
    have ne : |x-(k:ℝ)/j| < r := by
      have E : x-(k:ℝ)/j = ((j:ℝ)*x-k)/j := by field_simp
      rw [E,abs_div,abs_of_pos jp]
      refine (div_lt_div_of_pos_right hk jp).trans_le ?_
      rw [show γ/(j:ℝ)^3/j = γ/((j:ℝ)^3*j) by field_simp]
      unfold r
      exact div_le_div_of_nonneg_left hp.le (by positivity)
        (by rw [← pow_succ]; exact pow_le_pow_left₀ np.le (by exact_mod_cast hj.1) _)
    let i := ⌊D*((k:ℝ)/j-a)⌋
    have hi : P i := ⟨j,hj,k,rfl⟩
    refine mem_iUnion₂.mpr ⟨i,?_,?_⟩
    · have u : |D*((k:ℝ)/j-a)| ≤ D*(r+h) := by
        rw [abs_mul,abs_of_pos dp]
        apply mul_le_mul_of_nonneg_left _ dp.le
        rw [← abs_sub_comm] at ne
        exact (abs_sub_le _ x _).trans (add_le_add ne.le hx)
      rw [mul_add,abs_le] at u
      have fl : (i:ℝ) ≤ D*((k:ℝ)/j-a) := Int.floor_le _
      have fu : D*((k:ℝ)/j-a) < (i:ℝ)+1 := Int.lt_floor_add_one _
      have p : -(m:ℝ) - 6 ≤ i := by linarith
      have q : (i:ℝ) ≤ m + 6 := by linarith
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast p,by exact_mod_cast q⟩
    · rw [hy i hi j hj k rfl,abs_lt] at ne
      exact ⟨by linarith,by linarith⟩
  have card : (S.card : ℝ) ≤ 2*D*h+13 := by
    have e : S.card = 2*m+13 := by unfold S; rw [Int.card_Icc]; omega
    rw [e]
    push_cast
    linarith
  have len (i : ℤ) : volume (U i) = ENNReal.ofReal (2*r) := by
    unfold U
    rw [Real.volume_Ioo]
    congr 1
    ring
  refine (measure_mono cover).trans ((measure_biUnion_finset_le S U).trans ?_)
  simp only [len,Finset.sum_const,nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply (mul_le_mul_of_nonneg_right card (show 0 ≤ 2*r by positivity)).trans
  unfold D r
  field_simp
  nlinarith [show 0 < h*(N:ℝ)^2 by positivity]

end PlasmaLean.Circular.CoilControl
