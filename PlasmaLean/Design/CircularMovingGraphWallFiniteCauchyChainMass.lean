/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyChainBound

/-! # Uniform control of the symmetrizer and its spatial derivatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

variable {Ω ι : Type} [Fintype ι] {u v : Ω → Profile ι}
variable {A : Coeff ι} {ν : ι → (ι → ℝ) → ℝ}

open Chain

theorem Symmetric.mass_sup (a : Symmetric A ν)
    (h : ∀ i, Controlled (fun o x => u o x i)) (i : ι) :
    Sup (fun o x => ν i (u o x)) :=
  compose (a.metric i) (sup_value h)

theorem Symmetric.mass_dx (a : Symmetric A ν)
    (h : ∀ i, Controlled (fun o x => u o x i)) (i : ι) (d : Fin 3) :
    Sup (fun o x => dx d (fun y => ν i (u o y)) x) := by
  obtain ⟨B,_,b⟩ := state_bound (sup_value h)
  obtain ⟨D,p,k⟩ := state_bound (u := fun o x j => dx d (fun y => u o y j) x) (sup_dx h d)
  obtain ⟨C,c⟩ := (isCompact_closedBall (0 : ι → ℝ) B).exists_bound_of_continuousOn
    ((a.metric i).continuous_fderiv (by simp)).continuousOn
  refine ⟨fun o => smooth_dx d ((a.mass_sup h i).smooth o),max 0 C * D,
    mul_nonneg (le_max_left _ _) p,?_⟩
  intro o x
  have v := (sup_smooth (sup_value h) o).differentiable (by simp) x
  change |fderiv ℝ (ν i ∘ u o) x (coordVec d)| ≤ _
  rw [fderiv_comp _ ((a.metric i).differentiable (by simp) _) v,
    ContinuousLinearMap.comp_apply,state_deriv (sup_value h),← Real.norm_eq_abs]
  exact ((fderiv ℝ (ν i) (u o x)).le_opNorm _).trans
    (mul_le_mul ((c _ (state_mem (b o x))).trans (le_max_right _ _))
      (k o x) (norm_nonneg _) (le_max_left _ _))

end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
