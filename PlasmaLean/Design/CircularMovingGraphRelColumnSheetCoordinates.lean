/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWeakSpinEquation
public import PlasmaLean.Design.CircularMovingGraphRelCapTraceCases

/-! # Oriented normal coordinates for a translated planar interface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

open Change

namespace Sheet

/-- A proper rotation and an origin for the planar comparison.
The map acts on position, momentum and electromagnetic vectors. -/
structure Coordinates where
  O : Space ≃ₗᵢ[ℝ] Space
  origin : Space
  proper : ∀ u v, O (Fields.cross u v) = Fields.cross (O u) (O v)

namespace Coordinates

def axial (c : Coordinates) (x : Space) := c.O (x - c.origin) 2

private theorem halfTurn {n : Space} (u : ‖n‖ = 1) (x y : Space) :
    (ℝ ∙ n).reflection (Fields.cross x y) =
      Fields.cross ((ℝ ∙ n).reflection x) ((ℝ ∙ n).reflection y) := by
  have ip (a b : Space) : ⟪a,b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
    simp [PiLp.inner_apply,Fin.sum_univ_three]; ring
  have h : n 0 * n 0 + n 1 * n 1 + n 2 * n 2 = 1 := by
    rw [← ip,real_inner_self_eq_norm_sq,u,one_pow]
  simp only [Submodule.reflection_singleton_apply,u,ip,two_smul]
  ext i
  fin_cases i <;> simp [Fields.cross,crossProduct]
  · linear_combination 2*(x 1*y 2-x 2*y 1)*h
  · linear_combination 2*(x 2*y 0-x 0*y 2)*h
  · linear_combination 2*(x 0*y 1-x 1*y 0)*h

private theorem turn {n : Space} (u : n ≠ 0) (x y : Space) :
    (ℝ ∙ n).reflection (Fields.cross x y) =
      Fields.cross ((ℝ ∙ n).reflection x) ((ℝ ∙ n).reflection y) := by
  have p := norm_ne_zero_iff.mpr u
  have q : ‖‖n‖⁻¹ • n‖ = 1 := by
    rw [norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg n),inv_mul_cancel₀ p]
  have h := halfTurn q x y
  have same (A B : Submodule ℝ Space) [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
      (e : A = B) : A.reflection = B.reflection := by subst B; rfl
  rwa [same _ _ (Submodule.span_singleton_smul_eq
    (isUnit_iff_ne_zero.mpr (inv_ne_zero p)) n)] at h

def vertical : Space := EuclideanSpace.single 2 1

theorem vertical_norm : ‖vertical‖ = 1 := by simp [vertical]

theorem vertical_inner (x : Space) : ⟪vertical,x⟫ = x 2 := by
  simp [vertical]

/-- The case of antipodal normals uses a horizontal half-turn. -/
theorem choose {n : Space} (h : ‖n‖ = 1) (o : Space) :
    ∃ c : Coordinates, c.origin = o ∧ c.O n = vertical := by
  by_cases e : n - (-vertical) = 0
  · let u : Space := EuclideanSpace.single 0 1
    have nz : u ≠ 0 := by simp [u]
    refine ⟨⟨_,o,turn nz⟩,rfl,?_⟩
    change (ℝ ∙ u).reflection n = vertical
    rw [sub_eq_zero.mp e,Submodule.reflection_singleton_apply]
    have a : ⟪u,vertical⟫ = 0 := by
      simp [u,vertical]
    simp [a]
  refine ⟨⟨_,o,turn e⟩,rfl,?_⟩
  have a := Submodule.reflection_sub (v:=n) (w:=-vertical) (by rw [norm_neg,h,vertical_norm])
  rw [Submodule.reflection_orthogonal_apply,neg_inj] at a
  exact a

theorem align {v : Space} (u : ‖v‖ = 1) (w : Space) :
    ∃ c : Coordinates, c.origin = -w ∧ c.O v = -vertical ∧
      ∀ x, c.axial x = -⟪v,w+x⟫ := by
  obtain ⟨c,h,a⟩ := choose (n:=-v) (by rwa [norm_neg]) (-w)
  rw [map_neg,neg_eq_iff_eq_neg] at a
  refine ⟨c,h,a,fun x => ?_⟩
  rw [axial,h,sub_neg_eq_add,add_comm x,← vertical_inner,
    ← c.O.inner_map_map v (w+x),a,inner_neg_left,neg_neg]

end Coordinates

end Sheet

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
