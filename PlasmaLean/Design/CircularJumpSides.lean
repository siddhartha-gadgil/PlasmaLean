/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJumpSidesSum
public import PlasmaLean.Design.CircularJumpFarey

/-! # Two-sided accumulation at the same Diophantine exponent -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology MeasureTheory

theorem retained_three_sides {a η : ℝ} (hp : 0 < η) (ha : a ∈ retained η 3) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ∀ h : ℝ, 0 < h →
      (∃ x ∈ Ioo a (a+h), x ∈ retained γ 3) ∧
      (∃ x ∈ Ioo (a-h) a, x ∈ retained γ 3) := by
  let γ := min η 1 / 2048
  have pg : 0 < γ := by unfold γ; positivity
  have cap : 2048 * γ ≤ 1 := by unfold γ; linarith [min_le_right η 1]
  have small : 2048 * γ ≤ η := by unfold γ; linarith [min_le_left η 1]
  have hg : γ ≤ 1 := by linarith
  refine ⟨γ,pg,hg,?_⟩
  intro h ph
  have sz := sum_blocks hp ha ph pg small cap (fun _ hn => block_bound ph pg hg hn)
  have pick (u v : ℝ) (e : v-u = h) (l : a-h ≤ u) (r : v ≤ a+h) :
      ∃ x ∈ Ioo u v, x ∈ retained γ 3 := by
    have n : ¬ Ioo u v ⊆ discarded a h γ 3 := by
      intro i
      have w := (measure_mono i).trans sz
      rw [Real.volume_Ioo,e] at w
      exact (not_lt_of_ge w) ((ENNReal.ofReal_lt_ofReal_iff ph).mpr (half_lt_self ph))
    obtain ⟨x,hx,ne⟩ := not_subset.mp n
    exact ⟨x,hx,Classical.byContradiction fun bad =>
      ne ⟨abs_le.mpr (by constructor <;> linarith [hx.1,hx.2]),bad⟩⟩
  exact ⟨pick _ _ (by ring) (by linarith) le_rfl,pick _ _ (by ring) le_rfl (by linarith)⟩

end PlasmaLean.Circular.CoilControl
