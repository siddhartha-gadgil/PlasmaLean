/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingInteriorJets

/-! # Interior jet control by field error on a compact enlargement -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Metric Vacuum Fields Module

variable {U S : Set Space} {B : Space → Space}

/-- The explicit interior derivative estimate for the vacuum error field. -/
theorem core_estimate {y : Space} {r δ : ℝ} (pr : 0 < r) (k : ℕ)
    {F : Space → Space} (vf : VacuumField (ball y r) F) (vb : VacuumField (ball y r) B)
    (bd : ∀ x ∈ ball y r, ‖F x - B x‖ ≤ δ) :
    ‖iteratedFDeriv ℝ k F y - iteratedFDeriv ℝ k B y‖ ≤
      (2 ^ (finrank ℝ Space + 1) * finrank ℝ Space * k / r) ^ k * δ := by
  have h := (vf.sub vb).harmonicOnNhd.norm_iteratedFDeriv_le_of_norm_le bd pr k
  rw [iteratedFDeriv_sub_apply (vf.analyticOnNhd y (mem_ball_self pr)).contDiffAt
    (vb.analyticOnNhd y (mem_ball_self pr)).contDiffAt] at h
  exact h

/-- For each finite order, one compact enlargement and one error tolerance
work uniformly for all vacuum perturbations and all orders up to that order. -/
theorem core_jets (base : VacuumField U B) (cp : IsCompact S) (sub : S ⊆ U)
    (n : ℕ) {ε : ℝ} (pe : 0 < ε) :
    ∃ T : Set Space, IsCompact T ∧ T ⊆ U ∧ S ⊆ interior T ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ F : Space → Space, VacuumField (interior T) F →
        (∀ y ∈ T, ‖F y - B y‖ < δ) → ∀ k ≤ n, ∀ y ∈ S,
          ‖iteratedFDeriv ℝ k F y - iteratedFDeriv ℝ k B y‖ < ε := by
  obtain ⟨r,pr,inc⟩ := cp.exists_cthickening_subset_open base.isOpen sub
  let T := cthickening r S
  have ins : thickening r S ⊆ interior T :=
    interior_maximal (thickening_subset_cthickening _ _) isOpen_thickening
  let c (k : ℕ) : ℝ := (2 ^ (finrank ℝ Space + 1) * finrank ℝ Space * k / r) ^ k
  have cn (k : ℕ) : 0 ≤ c k := by unfold c; positivity
  let C := (∑ k ∈ Finset.range (n+1), c k) + 1
  have pc : 0 < C := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun k _ => cn k) one_pos
  have pd := div_pos pe pc
  refine ⟨T,cp.cthickening,inc,(self_subset_thickening pr S).trans ins,ε / C,pd,?_⟩
  intro F vf bd k hk y hy
  have sy := (ball_subset_thickening hy r).trans ins
  have h := core_estimate pr k (vf.mono isOpen_ball sy)
    (base.mono isOpen_ball (sy.trans (interior_subset.trans inc)))
    (fun x hx => (bd x (interior_subset (sy hx))).le)
  have lt : c k < C := lt_of_le_of_lt
    (Finset.single_le_sum (f := c) (fun j _ => cn j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
    (lt_add_one _)
  exact h.trans_lt ((mul_lt_mul_of_pos_right lt pd).trans_eq (mul_div_cancel₀ _ pc.ne'))

/-- Control the field and its Fréchet derivative on the same compact set. -/
theorem core_first (base : VacuumField U B) (cp : IsCompact S) (sub : S ⊆ U)
    {ε : ℝ} (pe : 0 < ε) :
    ∃ T : Set Space, IsCompact T ∧ T ⊆ U ∧ S ⊆ interior T ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ F : Space → Space, VacuumField (interior T) F →
        (∀ y ∈ T, ‖F y - B y‖ < δ) → ∀ y ∈ S,
          ‖F y - B y‖ < ε ∧ ‖fderiv ℝ F y - fderiv ℝ B y‖ < ε := by
  obtain ⟨T,ct,inc,ins,δ,pd,go⟩ := core_jets base cp sub 1 pe
  refine ⟨T,ct,inc,ins,min δ ε,lt_min pd pe,?_⟩
  intro F vf bd y hy
  refine ⟨(bd y (interior_subset (ins hy))).trans_le (min_le_right _ _),?_⟩
  have h := go F vf (fun x hx => (bd x hx).trans_le (min_le_left _ _)) 1 le_rfl y hy
  have a := vf.analyticOnNhd y (ins hy)
  have b := base.analyticOnNhd y (sub hy)
  rw [← iteratedFDeriv_sub_apply a.contDiffAt b.contDiffAt,norm_iteratedFDeriv_one,
    fderiv_sub a.differentiableAt b.differentiableAt] at h
  exact h

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
