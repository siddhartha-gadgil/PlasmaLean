/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularSmallTwist
public import Mathlib.Algebra.Order.ToIntervalMod

/-! # Extending the estimates on a fundamental rectangle to the whole strip -/

@[expose] public section
namespace PlasmaLean.Circular.Construction.Flow
open Real Set

variable {n : ℕ} {ε l u : ℝ} {E : Plane → Plane}

/-- Translation by periods preserves every derivative, including at the seam. -/
theorem SmallError.global (sm : SmallError n ε l u E) (x : Plane) (hx : x.2 ∈ Icc l u) :
    ContDiffAt ℝ n E x ∧ ∀ j : ℕ, j ≤ n → ‖iteratedFDeriv ℝ j E x‖ < ε := by
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico (by positivity : 0 < 2*π) x.1 0
  rw [zero_add] at hm
  let a : Plane := (-(m • (2*π)),0)
  have h : x+a ∈ Icc 0 (2*π) ×ˢ Icc l u := by
    simpa only [a,mem_prod,Prod.fst_add,Prod.snd_add,← sub_eq_add_neg,add_zero] using
      And.intro (Ico_subset_Icc_self hm) hx
  have eq : (fun z => E (z+a)) = E := by
    funext z
    have per : Function.Periodic (fun t => E (t,z.2)) (2*π) := fun t => sm.1 (t,z.2)
    rw [show z+a = (z.1 - m • (2*π),z.2) by ext <;> simp [a,sub_eq_add_neg]]
    exact per.sub_zsmul_eq (x := z.1) m
  obtain ⟨c,b⟩ := sm.2 (x+a) h
  constructor
  · rw [← eq]
    exact c.comp (f := fun z => z+a) x (by fun_prop)
  · intro j hj
    rw [← eq,iteratedFDeriv_comp_add_right]
    exact b j hj

/-- Operator norm control of the Hessian used for the nonlinear remainder. -/
theorem SmallError.second (sm : SmallError 2 ε l u E) (x : Plane) (hx : x.2 ∈ Icc l u) :
    ContDiffAt ℝ 2 E x ∧ ‖fderiv ℝ (fderiv ℝ E) x‖ ≤ ε := by
  obtain ⟨c,b⟩ := sm.global x hx
  refine ⟨by simpa using c,?_⟩
  rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
  exact (b 2 le_rfl).le

end PlasmaLean.Circular.Construction.Flow
