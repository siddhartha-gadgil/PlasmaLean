/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapTwoMaps
public import PlasmaLean.Design.CircularJumpSides

/-! # Simultaneous retention without increasing the Diophantine exponent -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal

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

theorem scaled_blocks {a η h γ K : ℝ} (hp : 0 < η) (ha : a ∈ retained η 3)
    (ph : 0 < h) (pk : 0 < K) (pg : 0 < γ) (small : 8192*K*γ ≤ η) (cap : 8192*K*γ ≤ 1)
    (big : 1 ≤ K) :
    volume (discarded a h γ 3) ≤ ENNReal.ofReal (h/(4*K)) := by
  classical
  have hγ : γ ≤ K*γ := le_mul_of_one_le_left pg.le big
  have hg : γ ≤ 1 := by linarith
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
  have first : 128*(2*K*γ)*(h/(N:ℝ)^2+1/(N:ℝ)^4) ≤ h/4 := by
    obtain ⟨y,hy,k,hk⟩ := (Nat.find_spec ex).2
    have lg := gap_large hp ha (le_refl 3) pn (h := h)
      ⟨y,hy,k,hk.trans_le (div_le_div_of_nonneg_right (by linarith) (by positivity))⟩
    have lo : (1:ℝ) ≤ N := by exact_mod_cast pn
    have l : h/(N:ℝ)^2 ≤ h := div_le_self ph.le (one_le_pow₀ lo)
    have r : 128*(2*K*γ)*(1/(N:ℝ)^4) ≤ h/8 := by
      field_simp at lg ⊢
      linarith
    rw [mul_add]
    nlinarith [mul_le_mul_of_nonneg_left l (show 0 ≤ 128*(2*K*γ) by positivity)]
  have bd (n : ℕ) : volume (A n) ≤ ENNReal.ofReal (h/(8*K)*(1/2)^n) := by
    apply (block_bound ph pg hg (a := a) (N := 2^n*N) (by positivity)).trans
    apply ENNReal.ofReal_le_ofReal
    have w := dyadic_weight pn ph (by positivity : 0 < 2*K*γ) first n
    apply le_of_mul_le_mul_left _ (show 0 < 2*K by positivity)
    rw [show 2*K*(h/(8*K)*(1/2)^n) = h/4*(1/2)^n by field_simp; norm_num]
    exact (le_of_eq (by ring)).trans w
  apply (measure_mono cover).trans
  apply (measure_iUnion_le _).trans
  apply (tsum_le_tsum (f := fun n => volume (A n))
    (g := fun n => ENNReal.ofReal (h/(8*K)*(1/2)^n)) bd).trans
  have lo : (0:ℝ) ≤ 1/2 := by norm_num
  have hi : (1:ℝ)/2 < 1 := by norm_num
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      ((summable_geometric_of_lt_one lo hi).mul_left _),
    tsum_mul_left,tsum_geometric_of_lt_one lo hi]
  exact ENNReal.ofReal_le_ofReal (by field_simp; norm_num)

theorem simultaneous_three {η γ a b c : ℝ} {K : ℝ≥0} {f g : ℝ → ℝ}
    (hp : 0 < η) (ha : a ∈ retained η 3) (hb : b ∈ retained η 3)
    (pk : 0 < K) (pg : 0 < γ) (small : 8192 * (K:ℝ) * γ ≤ η)
    (cap : 8192 * (K:ℝ) * γ ≤ 1) (big : 1 ≤ K)
    (fa : f c = a) (gb : g c = b) (lf : LipschitzWith 1 f)
    (lg : LipschitzWith 1 g) (af : AntilipschitzWith K f) (ag : AntilipschitzWith K g) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      (∃ x ∈ Ioo c (c+h), f x ∈ retained γ 3 ∧ g x ∈ retained γ 3) ∧
      (∃ x ∈ Ioo (c-h) c, f x ∈ retained γ 3 ∧ g x ∈ retained γ 3) := by
  have k : 0 < (K:ℝ) := pk
  filter_upwards [self_mem_nhdsWithin] with h ph
  change 0 < h at ph
  have e₁ := scaled_blocks hp ha ph k pg small cap (show (1:ℝ) ≤ K by exact_mod_cast big)
  have e₂ := scaled_blocks hp hb ph k pg small cap (show (1:ℝ) ≤ K by exact_mod_cast big)
  have pull {F : ℝ → ℝ} (anti : AntilipschitzWith K F) {s : Set ℝ}
      (bd : volume s ≤ ENNReal.ofReal (h/(4*(K:ℝ)))) :
      volume (F ⁻¹' s) ≤ ENNReal.ofReal (h/4) := by
    have bnd : volume (F ⁻¹' s) ≤ (K:ℝ≥0∞) * volume s := by
      simpa [hausdorffMeasure_real] using anti.hausdorffMeasure_preimage_le (d := 1) zero_le_one s
    apply (bnd.trans (mul_le_mul_right bd (K:ℝ≥0∞))).trans_eq
    rw [← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_mul k.le]
    congr 1
    field_simp
  let A := f ⁻¹' discarded a h γ 3
  let B := g ⁻¹' discarded b h γ 3
  have small : volume (A ∪ B) < ENNReal.ofReal h := by
    refine (measure_union_le _ _).trans_lt ((add_le_add (pull af e₁) (pull ag e₂)).trans_lt ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (ENNReal.ofReal_lt_ofReal_iff ph).mpr (by linarith)
  have pick (u v : ℝ) (e : v-u = h) (lo : c-h ≤ u) (hi : v ≤ c+h) :
      ∃ x ∈ Ioo u v, f x ∈ retained γ 3 ∧ g x ∈ retained γ 3 := by
    have n : ¬ Ioo u v ⊆ A ∪ B := by
      intro i
      have w := (measure_mono i).trans_lt small
      rw [Real.volume_Ioo,e] at w
      exact lt_irrefl _ w
    obtain ⟨x,hx,ne⟩ := not_subset.mp n
    have near : |x-c| ≤ h := abs_le.mpr (by constructor <;> linarith [hx.1,hx.2])
    have good {F : ℝ → ℝ} {d : ℝ} (lip : LipschitzWith 1 F) (eq : F c = d)
        (ok : F x ∉ discarded d h γ 3) : F x ∈ retained γ 3 := by
      by_contra bad
      have q := lip.dist_le_mul x c
      rw [eq,Real.dist_eq,Real.dist_eq] at q
      exact ok ⟨(show |F x-d| ≤ |x-c| by simpa using q).trans near,bad⟩
    exact ⟨x,hx,good lf fa (fun m => ne (.inl m)),good lg gb (fun m => ne (.inr m))⟩
  exact ⟨pick _ _ (by ring) (by linarith) le_rfl,pick _ _ (by ring) le_rfl (by linarith)⟩

end PlasmaLean.Circular.CoilControl
