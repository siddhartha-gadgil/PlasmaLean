/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSweepConstructionOuter
public import PlasmaLean.Design.CircularCoreCharts

/-! # Transport of the core and containment of the shell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set Filter Topology Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract
open scoped RealInnerProductSpace

open PhaseData

variable {R z S w : ℝ → ℝ → ℝ}

theorem shell_homeo (e : Space ≃ₜ Space) (fix : e (circle 0) = circle 0)
    (map : e '' range (torusMap R z) = range (torusMap S w)) :
    e '' core R z = core S w := by
  unfold core
  rw [← map,← e.image_compl]
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    have m := JoinedIn.map hx e.continuous.continuousOn
    rwa [fix] at m
  · intro x hx
    refine ⟨e.symm x,?_,e.apply_symm_apply _⟩
    have m := JoinedIn.map hx e.symm.continuous.continuousOn
    rwa [← fix,Homeomorph.symm_apply_apply,Set.image_image,
      show (fun x => e.symm (e x)) = id by funext y; simp,Set.image_id] at m

theorem shell_compact (e : Space ≃ₜ Space) (fix : e (circle 0) = circle 0)
    (map : e '' range (torusMap R z) = range (torusMap S w))
    (cp : IsCompact (closure (core R z))) : IsCompact (closure (core S w)) := by
  rw [← shell_homeo e fix map,← e.image_closure]
  exact cp.image e.continuous

theorem shell_subset (e : Space ≃ₜ Space) (fix : e (circle 0) = circle 0)
    (map : e '' range (torusMap R z) = range (torusMap S w))
    {V : Set Space} (off : ∀ x ∉ V, e x = x)
    (sub : range (torusMap R z) ⊆ V) (cl : IsClosed (range (torusMap R z))) :
    closure (core S w) \ core R z ⊆ V := by
  rw [← shell_homeo e fix map,← e.image_closure]
  rintro x ⟨⟨y,hy,eq⟩,out⟩
  by_contra hn
  have same := e.injective (eq.trans (off x hn).symm)
  subst y
  exact hn (sub (component_frontier cl (circle 0) ⟨hy,fun h => out (interior_subset h)⟩))

end PlasmaLean.Circular.Construction.Flow.Persist
