/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! # Uniform derivative bounds near a compact part of the zero section -/

@[expose] public section
namespace PlasmaLean.Circular
open Set Filter
open scoped Topology
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A single closed strip supports the local predicate and bounds all
ambient derivatives up to the prescribed finite order, including order zero. -/
theorem compact_bounds {f : ℝ × E → F} {S : Set E} {P : ℝ × E → Prop}
    (n : ℕ) (compact : IsCompact S)
    (smooth : ∀ z ∈ S, ContDiffAt ℝ n f (0,z))
    (near : ∀ z ∈ S, ∀ᶠ p in 𝓝 ((0:ℝ),z), P p) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ p ∈ Icc (-δ) δ ×ˢ S,
      P p ∧ ContDiffAt ℝ n f p ∧ ∀ j : ℕ, j ≤ n → ‖iteratedFDeriv ℝ j f p‖ ≤ C := by
  let U := {p : ℝ × E | P p ∧ ContDiffAt ℝ n f p}
  have hs : {(0:ℝ)} ×ˢ S ⊆ interior U := by
    rintro ⟨e,z⟩ ⟨he,hz⟩
    change e = 0 at he
    subst e
    exact mem_interior_iff_mem_nhds.mpr
      ((near z hz).and ((smooth z hz).eventually (by simp)))
  obtain ⟨a,b,ha,_,h₁,h₂,h₃⟩ :=
    generalized_tube_lemma isCompact_singleton compact isOpen_interior hs
  obtain ⟨δ,hδ,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (ha.mem_nhds (h₁ (mem_singleton _)))
  rw [Real.closedBall_eq_Icc,zero_sub,zero_add] at hsub
  have strip : Icc (-δ) δ ×ˢ S ⊆ U := (prod_mono hsub h₂).trans (h₃.trans interior_subset)
  have bound (j : Fin (n+1)) :
      ∃ M : ℝ, ∀ p ∈ Icc (-δ) δ ×ˢ S, ‖iteratedFDeriv ℝ j.val f p‖ ≤ M := by
    apply (isCompact_Icc.prod compact).exists_bound_of_continuousOn
    intro p hp
    have hj : j.val ≤ n := Nat.le_of_lt_succ j.isLt
    exact ((strip hp).2.continuousAt_iteratedFDeriv (by exact_mod_cast hj)).continuousWithinAt
  choose M hM using bound
  obtain ⟨C,hC⟩ := (finite_range M).bddAbove
  refine ⟨δ,|C|+1,hδ,by positivity,?_⟩
  intro p hp
  refine ⟨(strip hp).1,(strip hp).2,?_⟩
  intro j hj
  let i : Fin (n+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  exact (hM i p hp).trans ((hC (mem_range_self i)).trans
    ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)))

end PlasmaLean.Circular
