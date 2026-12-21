/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSweepConstructionOuter
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Ambient homeomorphisms extending a small Lipschitz displacement -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields Real Axis

open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract CircleEquation

open scoped NNReal

theorem small_extension : ∃ κ : ℝ, 0 < κ ∧ ∀ (S : Set Space) (f : Space → Space),
    (∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) ≤ κ * dist x y) →
      ∃ e : Space ≃ₜ Space, ∀ x ∈ S, e x = x + f x := by
  let L := lipschitzExtensionConstant Space
  let K : ℝ≥0 := 1/(L+1)
  have pk : 0 < K := by unfold K; positivity
  refine ⟨K,pk,?_⟩
  intro S f h
  have lf : LipschitzOnWith K f S := LipschitzOnWith.of_dist_le_mul h
  obtain ⟨g,lg,eq⟩ := lf.extend_finite_dimension
  let F := fun x => x + g x
  let E := ContinuousLinearEquiv.refl ℝ Space
  have app : ApproximatesLinearOn F (E : Space →L[ℝ] Space) univ (L*K) := by
    intro x _ y _
    change ‖x + g x - (y + g y) - (x-y)‖ ≤ _
    rw [show x + g x - (y + g y) - (x-y) = g x - g y by abel]
    simpa only [dist_eq_norm] using lg.dist_le_mul x y
  have small : L*K < 1 := by
    unfold K
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    simp
  let e := app.toHomeomorph F (Or.inr (by simpa [E] using small))
  exact ⟨e,fun x hx => congrArg (x + ·) (eq hx).symm⟩

end PlasmaLean.Circular.Construction.Flow.Persist
