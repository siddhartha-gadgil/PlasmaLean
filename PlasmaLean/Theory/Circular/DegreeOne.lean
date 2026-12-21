/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith

/-! # Surjectivity of a degree-one lift of a circle map -/

public section
namespace PlasmaLean.Circular
open Set

/-- A continuous lift commuting with translation by a positive period
takes every real value. No monotonicity is required. -/
theorem degree_one {g : ℝ → ℝ} {T : ℝ} (ht : 0 < T) (cg : Continuous g)
    (per : ∀ x, g (x+T) = g x + T) : Function.Surjective g := by
  have periodic : Function.Periodic (fun x => g x - x) T := by
    intro x
    simp only [per]
    ring
  intro y
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico ht y (g 0)
  have hy : y - n • T ∈ Icc (g 0) (g T) := by
    rw [show g T = g 0 + T by simpa using per 0]
    exact Ico_subset_Icc_self hn
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc ht.le cg.continuousOn hy
  refine ⟨x+n • T,?_⟩
  have h : g (x+n • T) - (x+n • T) = g x - x := periodic.zsmul n x
  linarith

end PlasmaLean.Circular
