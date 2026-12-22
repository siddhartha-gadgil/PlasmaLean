/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapLarge

/-! # Summing local exclusions at the same Diophantine exponent -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology MeasureTheory

private theorem dyadic_block {N j : ℕ} (p : 0 < N) (lo : N ≤ j) :
    ∃ n : ℕ, j ∈ Ico (2^n*N) (2*(2^n*N)) := by
  have e : ∃ n : ℕ, j < 2*(2^n*N) := by
    refine ⟨j, Nat.lt_two_pow_self.trans_le ?_⟩
    have h : 2^j ≤ 2^j*N := Nat.le_mul_of_pos_right _ p
    omega
  refine ⟨Nat.find e,?_,Nat.find_spec e⟩
  cases h : Nat.find e with
  | zero => simpa using lo
  | succ n =>
    have a := le_of_not_gt (Nat.find_min e (show n < Nat.find e by omega))
    simpa [pow_succ',mul_assoc] using a

private theorem dyadic_weight {N : ℕ} {h γ : ℝ} (p : 0 < N) (ph : 0 < h) (pg : 0 < γ)
    (first : 128*γ*(h/(N:ℝ)^2+1/(N:ℝ)^4) ≤ h/4) (n : ℕ) :
    128*γ*(h/((↑(2^n*N : ℕ)):ℝ)^2+1/((↑(2^n*N : ℕ)):ℝ)^4) ≤ h/4*(1/2)^n := by
  induction n with
  | zero => simpa using first
  | succ n ih =>
    rw [pow_succ (1/2:ℝ),← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by norm_num))
    rw [pow_succ' (2:ℕ),mul_assoc (2:ℕ),Nat.cast_mul,Nat.cast_ofNat]
    have pn : (0:ℝ) < ↑(2^n*N : ℕ) := by positivity
    field_simp
    nlinarith [show 0 ≤ h*(↑(2^n*N : ℕ):ℝ)^2 by positivity]

theorem sum_blocks {a η h γ : ℝ} (hp : 0 < η) (ha : a ∈ retained η 3)
    (ph : 0 < h) (pg : 0 < γ) (small : 2048*γ ≤ η) (cap : 2048*γ ≤ 1)
    (blocks : ∀ N : ℕ, 0 < N → volume (⋃ j ∈ Ico N (2*N), gap a h γ 3 j) ≤
      ENNReal.ofReal (128*γ*(h/(N:ℝ)^2+1/(N:ℝ)^4))) :
    volume (discarded a h γ 3) ≤ ENNReal.ofReal (h/2) := by
  classical
  rcases (discarded a h γ 3).eq_empty_or_nonempty with e | ⟨x,hx⟩
  · simp [e]
  have denom {y} (hy : y ∈ discarded a h γ 3) : ∃ j : ℕ, 0 < j ∧ y ∈ gap a h γ 3 j := by
    obtain ⟨dist,bad⟩ := hy
    change ¬ ∀ j : ℕ, 0 < j → ∀ k : ℤ, γ / (j:ℝ)^3 ≤ |(j:ℝ)*y-k| at bad
    push Not at bad
    obtain ⟨j,hj,k,hk⟩ := bad
    exact ⟨j,hj,dist,k,hk⟩
  have ex : ∃ j : ℕ, 0 < j ∧ (gap a h γ 3 j).Nonempty := by
    obtain ⟨j,hj,bad⟩ := denom hx
    exact ⟨j,hj,x,bad⟩
  let N := Nat.find ex
  have pn : 0 < N := (Nat.find_spec ex).1
  let A := fun n : ℕ => ⋃ j ∈ Ico (2^n*N) (2*(2^n*N)), gap a h γ 3 j
  have cover : discarded a h γ 3 ⊆ ⋃ n, A n := by
    intro y hy
    obtain ⟨j,hj,bad⟩ := denom hy
    obtain ⟨k,hk⟩ := dyadic_block pn (Nat.find_min' ex ⟨hj,y,bad⟩)
    exact mem_iUnion.mpr ⟨k,mem_iUnion₂.mpr ⟨j,hk,bad⟩⟩
  have first : 128*γ*(h/(N:ℝ)^2+1/(N:ℝ)^4) ≤ h/4 := by
    obtain ⟨y,hy,k,hk⟩ := (Nat.find_spec ex).2
    have lg := gap_large hp ha (le_refl 3) pn (h := h)
      ⟨y,hy,k,hk.trans_le (div_le_div_of_nonneg_right (by linarith) (by positivity))⟩
    have lo : (1:ℝ) ≤ N := by exact_mod_cast pn
    have l : h/(N:ℝ)^2 ≤ h := div_le_self ph.le (one_le_pow₀ lo)
    have r : 128*γ*(1/(N:ℝ)^4) ≤ h/8 := by
      field_simp at lg ⊢
      linarith
    rw [mul_add]
    nlinarith [mul_le_mul_of_nonneg_left l (show 0 ≤ 128*γ by positivity)]
  have bd (n : ℕ) : volume (A n) ≤ ENNReal.ofReal (h/4*(1/2)^n) :=
    (blocks _ (by positivity)).trans (ENNReal.ofReal_le_ofReal (dyadic_weight pn ph pg first n))
  apply (measure_mono cover).trans
  apply (measure_iUnion_le _).trans
  apply (tsum_le_tsum (f := fun n => volume (A n))
    (g := fun n => ENNReal.ofReal (h/4*(1/2)^n)) bd).trans
  have lo : (0:ℝ) ≤ 1/2 := by norm_num
  have hi : (1:ℝ)/2 < 1 := by norm_num
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      ((summable_geometric_of_lt_one lo hi).mul_left _),
    tsum_mul_left,tsum_geometric_of_lt_one lo hi]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end PlasmaLean.Circular.CoilControl
