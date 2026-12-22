/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapMatch

/-! # Simultaneous retention under two changes of parameter -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal

theorem simultaneous_maps {γ a b c : ℝ} {K : ℝ≥0} {f g : ℝ → ℝ}
    (hp : 0 < γ) (hg : γ ≤ 2) (ha : a ∈ retained γ 3) (hb : b ∈ retained γ 3)
    (pk : 0 < K) (fa : f c = a) (gb : g c = b) (lf : LipschitzWith 1 f)
    (lg : LipschitzWith 1 g) (af : AntilipschitzWith K f) (ag : AntilipschitzWith K g) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      (∃ x ∈ Ioo c (c+h), f x ∈ retained (γ/2) 6 ∧ g x ∈ retained (γ/2) 6) ∧
      (∃ x ∈ Ioo (c-h) c, f x ∈ retained (γ/2) 6 ∧ g x ∈ retained (γ/2) 6) := by
  have k : 0 < (K:ℝ) := pk
  have ep : 0 < 1/(4*(K:ℝ)) := by positivity
  filter_upwards [gap_density hp hg ha (by norm_num : 3+2 ≤ 6) ep,
    gap_density hp hg hb (by norm_num : 3+2 ≤ 6) ep,self_mem_nhdsWithin] with h e₁ e₂ ph
  change 0 < h at ph
  have pull {F : ℝ → ℝ} (anti : AntilipschitzWith K F) {s : Set ℝ}
      (bd : volume s ≤ ENNReal.ofReal (1/(4*(K:ℝ))*h)) :
      volume (F ⁻¹' s) ≤ ENNReal.ofReal (h/4) := by
    have bnd : volume (F ⁻¹' s) ≤ (K:ℝ≥0∞) * volume s := by
      simpa [hausdorffMeasure_real] using anti.hausdorffMeasure_preimage_le (d := 1) zero_le_one s
    apply (bnd.trans (mul_le_mul_right bd (K:ℝ≥0∞))).trans_eq
    rw [← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_mul k.le]
    congr 1
    field_simp
  let A := f ⁻¹' discarded a h (γ/2) 6
  let B := g ⁻¹' discarded b h (γ/2) 6
  have small : volume (A ∪ B) < ENNReal.ofReal h := by
    refine (measure_union_le _ _).trans_lt ((add_le_add (pull af e₁) (pull ag e₂)).trans_lt ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (ENNReal.ofReal_lt_ofReal_iff ph).mpr (by linarith)
  have pick (u v : ℝ) (e : v-u = h) (lo : c-h ≤ u) (hi : v ≤ c+h) :
      ∃ x ∈ Ioo u v, f x ∈ retained (γ/2) 6 ∧ g x ∈ retained (γ/2) 6 := by
    have n : ¬ Ioo u v ⊆ A ∪ B := by
      intro i
      have w := (measure_mono i).trans_lt small
      rw [Real.volume_Ioo,e] at w
      exact lt_irrefl _ w
    obtain ⟨x,hx,ne⟩ := not_subset.mp n
    have near : |x-c| ≤ h := abs_le.mpr (by constructor <;> linarith [hx.1,hx.2])
    have good {F : ℝ → ℝ} {d : ℝ} (lip : LipschitzWith 1 F) (eq : F c = d)
        (ok : F x ∉ discarded d h (γ/2) 6) : F x ∈ retained (γ/2) 6 := by
      by_contra bad
      have q := lip.dist_le_mul x c
      rw [eq,Real.dist_eq,Real.dist_eq] at q
      exact ok ⟨(show |F x-d| ≤ |x-c| by simpa using q).trans near,bad⟩
    exact ⟨x,hx,good lf fa (fun m => ne (.inl m)),good lg gb (fun m => ne (.inr m))⟩
  exact ⟨pick _ _ (by ring) (by linarith) le_rfl,pick _ _ (by ring) le_rfl (by linarith)⟩

end PlasmaLean.Circular.CoilControl
