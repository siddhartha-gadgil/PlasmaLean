/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJetComposition

/-! # Composition bounds for scalar functions in the frame equations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.CircleEquation



open Set

theorem Jet.compact_comp (n l : ℕ) (A : ℝ) {g : ℝ → ℝ} {a b : ℝ}
    (hg : ∀ x ∈ Icc a b, ContDiffAt ℝ n g x) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {d : ℝ} {f : ℝ → ℝ}, 1 ≤ d → Jet n l d A f →
      (∀ x, f x ∈ Ioo a b) → Jet n l d M (g ∘ f) := by
  have h (j : Fin (n+1)) : ContinuousOn (iteratedFDeriv ℝ j.val g) (Icc a b) := by
    intro x hx
    have hj : j.val ≤ n := by omega
    exact ((hg x hx).continuousAt_iteratedFDeriv (by exact_mod_cast hj)).continuousWithinAt
  choose B hb using fun j => isCompact_Icc.exists_bound_of_continuousOn (h j)
  obtain ⟨C,hC⟩ := (finite_range B).bddAbove
  refine ⟨max 1 (n.factorial * max 0 C * (max 1 A)^n * 2^(n*l)),le_max_left _ _,?_⟩
  intro d f hd hf mem
  have hf' := hf.weaken hd le_rfl (le_max_right 1 A)
  have cg : ContDiffOn ℝ n g (Ioo a b) :=
    fun x hx => (hg x (Ioo_subset_Icc_self hx)).contDiffWithinAt
  have bg : ∀ j : ℕ, j ≤ n → ∀ x ∈ Ioo a b, ‖iteratedDeriv j g x‖ ≤ max 0 C := by
    intro j hj x hx
    let i : Fin (n+1) := ⟨j,by omega⟩
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact (hb i x (Ioo_subset_Icc_self hx)).trans ((hC (mem_range_self i)).trans (le_max_right _ _))
  exact (hf'.comp_reserve hd (le_max_left _ _) isOpen_Ioo (range_subset_iff.mpr mem) cg
    (le_max_left _ _) bg).weaken hd le_rfl (le_max_right _ _)

theorem Jet.inv_close (n l : ℕ) (A : ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {d : ℝ} {f : ℝ → ℝ}, 1 ≤ d → Jet n l d A f →
      (∀ x, |f x - 1| ≤ 1/2) → Jet n l d M (fun x => (f x)⁻¹) := by
  have h : ∀ x ∈ Icc (1/4:ℝ) 2, ContDiffAt ℝ n (fun y : ℝ => y⁻¹) x :=
    fun x hx => contDiffAt_id.inv (show x ≠ 0 by linarith [hx.1])
  obtain ⟨M,hm,b⟩ := Jet.compact_comp n l A h
  refine ⟨M,hm,fun hd hf c => b hd hf ?_⟩
  intro x
  obtain ⟨u,v⟩ := abs_le.mp (c x)
  constructor <;> linarith

theorem Jet.exp_close (n l : ℕ) (A : ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {d : ℝ} {f : ℝ → ℝ}, 1 ≤ d → Jet n l d A f →
      (∀ x, |f x| ≤ 1) → Jet n l d M (fun x => Real.exp (f x)) := by
  have h : ∀ x ∈ Icc (-2:ℝ) 2, ContDiffAt ℝ n Real.exp x := fun _ _ => by fun_prop
  obtain ⟨M,hm,b⟩ := Jet.compact_comp n l A h
  refine ⟨M,hm,fun hd hf c => b hd hf ?_⟩
  intro x
  obtain ⟨u,v⟩ := abs_le.mp (c x)
  constructor <;> linarith

theorem Jet.ratio_close (n l : ℕ) (A : ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {d : ℝ} {f : ℝ → ℝ}, 1 ≤ d → Jet n l d A f →
      (∀ x, |f x| ≤ 1/4) → Jet n l d M (fun x => logRatio (f x)) := by
  have h : ∀ x ∈ Icc (-1/2:ℝ) (1/2), ContDiffAt ℝ n logRatio x :=
    fun x hx => (analyticAt_logRatio (x := x) (by linarith [hx.1])).contDiffAt
  obtain ⟨M,hm,b⟩ := Jet.compact_comp n l A h
  refine ⟨M,hm,fun hd hf c => b hd hf ?_⟩
  intro x
  obtain ⟨u,v⟩ := abs_le.mp (c x)
  constructor <;> linarith

end PlasmaLean.Circular.Construction.Flow.CircleEquation
