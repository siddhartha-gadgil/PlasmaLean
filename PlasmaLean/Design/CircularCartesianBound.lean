/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCartesianTotal

/-! # Uniform bounds for finite winding currents including conductor boundaries -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Fields Set Metric Real

theorem Mount.volumeCurrent_bounded (m : Mount) {ρ : ℝ} (h : ρ < m.R) (I : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖m.volumeCurrent ρ I x‖ ≤ C := by
  obtain ⟨c,hc⟩ := ((isCompact_closedBall (0 : DiskPoint) ρ).prod isCompact_Icc).exists_bound_of_continuousOn
    (m.current_cont h I)
  refine ⟨max 0 c,le_max_left _ _,fun x => ?_⟩
  by_cases hx : x ∈ m.conductor ρ
  · obtain ⟨p,hp,rfl⟩ := hx
    rw [m.current_chart h I hp]
    exact (hc (split3 p) ⟨hp.1,Ico_subset_Icc_self hp.2⟩).trans (le_max_right _ _)
  · rw [m.current_off I hx,norm_zero]
    exact le_max_left _ _

theorem total_bounded {K : Set Space} {N : ℕ} (m : Fin N → Mount) {ρ : ℝ}
    (clear : ∀ i, (m i).Clear K ρ) (b : Fin N → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖totalCurrent m ρ b x‖ ≤ C := by
  choose c hn hc using fun i => (m i).volumeCurrent_bounded (clear i).2.1 (b i)
  exact ⟨∑ i, c i, Finset.sum_nonneg fun i _ => hn i, fun x =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hc i x)⟩

end PlasmaLean.Circular.CoilControl
