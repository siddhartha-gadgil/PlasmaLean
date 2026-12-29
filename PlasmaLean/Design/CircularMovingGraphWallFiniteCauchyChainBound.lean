/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyCommutator

/-! # Uniform state bounds and smooth functions of a bounded family -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

variable {Ω ι : Type} [Fintype ι] {u v : Ω → Profile ι}
variable {A : Coeff ι} {ν : ι → (ι → ℝ) → ℝ}

namespace Chain

/-- Uniform scalar bounds give a single compact state ball, independent
of the profile parameter and spatial position. -/
theorem state_bound (h : ∀ i, Sup (fun o x => u o x i)) :
    ∃ C ≥ (0:ℝ), ∀ o x, ‖u o x‖ ≤ C := by
  choose b p q using fun i => (h i).bound
  have k : 0 ≤ ∑ i, b i := Finset.sum_nonneg fun i _ => p i
  refine ⟨_,k,?_⟩
  intro o x
  rw [pi_norm_le_iff_of_nonneg k]
  intro i
  rw [Real.norm_eq_abs]
  exact (q i o x).trans (Finset.single_le_sum (f := b) (fun j _ => p j) (Finset.mem_univ i))

theorem sup_smooth (h : ∀ i, Sup (fun o x => u o x i)) (o : Ω) :
    ContDiff ℝ ∞ (u o) :=
  contDiff_pi.mpr fun i => (h i).smooth o

omit [Fintype ι] in
theorem sup_value (h : ∀ i, Controlled (fun o x => u o x i)) (i : ι) :
    Sup (fun o x => u o x i) :=
  (h i).small [] (by simp)

omit [Fintype ι] in
theorem sup_dx (h : ∀ i, Controlled (fun o x => u o x i)) (a : Fin 3) (i : ι) :
    Sup (fun o x => dx a (fun y => u o y i) x) :=
  (h i).small [a] (by simp)

theorem state_mem {C : ℝ} {x : ι → ℝ} (b : ‖x‖ ≤ C) :
    x ∈ closedBall 0 C := by simpa only [mem_closedBall,dist_zero_right] using b

theorem compose {F : (ι → ℝ) → ℝ} (a : ContDiff ℝ ∞ F)
    (h : ∀ i, Sup (fun o x => u o x i)) :
    Sup (fun o x => F (u o x)) := by
  obtain ⟨B,_,b⟩ := state_bound h
  obtain ⟨C,k⟩ := (isCompact_closedBall (0 : ι → ℝ) B).exists_bound_of_continuousOn
    a.continuous.continuousOn
  refine ⟨fun o => a.comp (sup_smooth h o),max 0 C,le_max_left _ _,fun o x => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (k _ (state_mem (b o x))).trans (le_max_right _ _)

theorem state_deriv (h : ∀ i, Sup (fun o x => u o x i)) (o : Ω) (x : Space)
    (a : Fin 3) :
    fderiv ℝ (u o) x (coordVec a) = fun i => dx a (fun y => u o y i) x := by
  ext i
  rw [dx,fderiv_apply ((sup_smooth h o).differentiable (by simp) x)]
  rfl

end Chain

end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
