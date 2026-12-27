/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-! # The resolvent and dense range of an injective skew operator -/

@[expose] public section
noncomputable section

namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Skew
open scoped RealInnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (K : X →L[ℝ] X) (sk : ∀ x, ⟪K x,x⟫ = 0)
include sk

/-- Invert a nonzero negative scalar shift by the coercivity of its negative. -/
theorem resolvent {ε : ℝ} (p : 0 < ε) :
    ∃ A : X →L[ℝ] X, (∀ x, K (A x) - ε • A x = x) ∧ ∀ x, ‖A (K x)‖ ≤ ‖x‖ := by
  let L := ε • ContinuousLinearMap.id ℝ X - K
  let B : X →L[ℝ] X →L[ℝ] ℝ := (innerSL ℝ).comp L
  have c : IsCoercive B := by
    refine ⟨ε,p,?_⟩
    intro x
    change ε * ‖x‖ * ‖x‖ ≤ ⟪ε • x - K x,x⟫
    rw [inner_sub_left,sk,sub_zero,real_inner_smul_left,real_inner_self_eq_norm_sq,
      pow_two,mul_assoc]
  let T := c.continuousLinearEquivOfBilin
  have eq (x) : ε • x - K x = T x :=
    c.unique_continuousLinearEquivOfBilin (fun _ => rfl)
  let A := -T.symm.toContinuousLinearMap
  have inv (x) : K (A x) - ε • A x = x := by
    rw [← neg_sub,eq]
    change -T (-T.symm x) = x
    rw [map_neg,T.apply_symm_apply,neg_neg]
  refine ⟨A,inv,?_⟩
  intro x
  let y := A (K x)
  have h : K (y-x) = ε • y := by
    rw [map_sub,sub_eq_iff_eq_add',← sub_eq_iff_eq_add]
    exact inv (K x)
  have z := sk (y-x)
  rw [h,real_inner_smul_left,inner_sub_right,mul_eq_zero] at z
  have e := sub_eq_zero.mp (z.resolve_left p.ne')
  rw [real_inner_self_eq_norm_sq] at e
  have b := e.trans_le (real_inner_le_norm y x)
  rcases (norm_nonneg y).eq_or_lt with a|a
  · exact a.symm.trans_le (norm_nonneg x)
  rw [pow_two] at b
  exact le_of_mul_le_mul_left b a

/-- The orthogonal complement of the range is contained in the kernel. -/
theorem dense_range (inj : Function.Injective K) : DenseRange K := by
  change Dense (K.range : Set X)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,← Submodule.orthogonal_orthogonal_eq_closure]
  rw [Submodule.orthogonal_eq_top_iff,Submodule.eq_bot_iff]
  intro x hx
  have e := sk (x + K x)
  have z : ⟪K (K x),x⟫ = 0 := hx _ ⟨K x,rfl⟩
  rw [map_add,inner_add_left,inner_add_right,inner_add_right,sk,sk,z] at e
  apply inj
  rw [map_zero]
  simpa using e

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Skew
