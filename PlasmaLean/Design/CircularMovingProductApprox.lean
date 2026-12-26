/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingVariationalEquilibrium

/-! # Finite-rank approximation on product spaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology
open scoped RealInnerProductSpace

variable {X₁ X₂ Y₁ Y₂ : Type*}
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]

theorem product_approx {M₁ : X₁ →L[ℝ] Y₁} {M₂ : X₂ →L[ℝ] Y₂}
    (h₁ : M₁ ∈ closure {F : X₁ →L[ℝ] Y₁ | FiniteDimensional ℝ F.range})
    (h₂ : M₂ ∈ closure {F : X₂ →L[ℝ] Y₂ | FiniteDimensional ℝ F.range}) :
    M₁.prodMap M₂ ∈ closure {F : X₁ × X₂ →L[ℝ] Y₁ × Y₂ | FiniteDimensional ℝ F.range} := by
  apply Metric.mem_closure_iff.mpr
  intro ε pe
  obtain ⟨F,hf,df⟩ := Metric.mem_closure_iff.mp h₁ ε pe
  obtain ⟨G,hg,dg⟩ := Metric.mem_closure_iff.mp h₂ ε pe
  refine ⟨F.prodMap G,?_,?_⟩
  · change FiniteDimensional ℝ F.range at hf
    change FiniteDimensional ℝ G.range at hg
    change FiniteDimensional ℝ (F.prodMap G).range
    rw [show (F.prodMap G).range = F.range.prod G.range from
      SetLike.coe_injective Set.range_prodMap]
    exact Module.Finite.equiv (Submodule.prodEquiv F.range G.range).symm
  rw [dist_eq_norm] at df dg ⊢
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_)
    (max_lt df dg)
  intro x
  change ‖((M₁-F) x.1,(M₂-G) x.2)‖ ≤ _
  rw [Prod.norm_def,Prod.norm_def x]
  exact max_le (((M₁-F).le_opNorm _).trans
    (mul_le_mul (le_max_left _ _) (le_max_left _ _) (norm_nonneg _) (by positivity)))
    (((M₂-G).le_opNorm _).trans
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _) (by positivity)))

end PlasmaLean.Circular.Construction.Flow.Persist
