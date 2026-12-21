/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGermConstruction

/-! # Matching two angular lifts at a phase and its translate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Real

theorem phase_coincides {X Y : ℝ → ℝ} (cx : Continuous X) (cy : Continuous Y)
    (sy : StrictMono Y) (px : ∀ t, X (t+2*π) = X t+2*π)
    (py : ∀ t, Y (t+2*π) = Y t+2*π) (Ω : ℝ) :
    ∃ a b : ℝ, X a = Y b ∧ X (a+Ω) = Y (b+Ω) := by
  let H := (sy.orderIsoOfSurjective Y (degree_one two_pi_pos cy py)).toHomeomorph
  let Z := H.symm ∘ X
  have eq (t) : Y (Z t) = X t := H.apply_symm_apply (X t)
  let d := fun t => Z t - t
  have cd : Continuous d := (H.symm.continuous.comp cx).sub continuous_id
  have per : Function.Periodic d (2*π) := by
    intro t
    have h : Z (t+2*π) = Z t + 2*π := sy.injective (by rw [eq,py,eq,px])
    simp [d,h]
  have ne : (Icc 0 (2*π)).Nonempty := nonempty_Icc.mpr two_pi_pos.le
  obtain ⟨u,_,lo⟩ := isCompact_Icc.exists_isMinOn ne cd.continuousOn
  obtain ⟨v,_,hi⟩ := isCompact_Icc.exists_isMaxOn ne cd.continuousOn
  have bound (t : ℝ) : d u ≤ d t ∧ d t ≤ d v := by
    obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos t 0
    rw [zero_add] at hk
    rw [← per.sub_zsmul_eq k (x := t)]
    exact ⟨lo (Ico_subset_Icc_self hk),hi (Ico_subset_Icc_self hk)⟩
  have step : Continuous (fun t => d (t+Ω)) := cd.comp (continuous_id.add continuous_const)
  obtain ⟨a,ha⟩ := intermediate_value_univ₂ cd step (bound (u+Ω)).1 (bound (v+Ω)).2
  change Z a - a = Z (a+Ω) - (a+Ω) at ha
  exact ⟨a,Z a,(eq a).symm,(eq (a+Ω)).symm.trans (congrArg Y (by linarith))⟩

end PlasmaLean.Circular.Construction.Flow
