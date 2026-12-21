/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSweepConstructionOuter

/-! # Descending torus displacement and nesting the closed inner core -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields Real Axis

open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract CircleEquation

variable {R z S w : ℝ → ℝ → ℝ}

theorem descend (i : EmbeddedTorus R z) (o : EmbeddedTorus S w) :
    ∃ f : Space → Space, ∀ q, f (torusMap R z q) = torusMap S w q - torusMap R z q := by
  refine ⟨fun x => torusEmb S w (Function.invFun (torusEmb R z) x) - x,fun q => ?_⟩
  dsimp only
  rw [← i.periodicTorus.torusEmb_proj,Function.leftInverse_invFun i.injective_torusEmb _,
    o.periodicTorus.torusEmb_proj]

theorem nest_core (_i : EmbeddedTorus R z) (o : EmbeddedTorus S w)
    (_ne : (PhaseData.core R z).Nonempty)
    (apart : Disjoint (range (torusMap S w)) (closure (PhaseData.core R z))) :
    closure (PhaseData.core R z) ⊆ PhaseData.core S w := by
  let U := (range (torusMap S w))ᶜ
  have sub : closure (PhaseData.core R z) ⊆ U := fun _ h => Set.disjoint_left.mp apart.symm h
  intro y hy
  have m : y ∈ pathComponentIn U y := JoinedIn.refl (sub hy)
  have op : IsOpen U := o.isCompact_isClosed_range.2.1.isOpen_compl
  obtain ⟨u,hu,ku⟩ := mem_closure_iff.mp hy _ (op.pathComponentIn y) m
  have a : JoinedIn (range (torusMap R z))ᶜ (circle 0) u := ku
  have b : JoinedIn U y u := hu
  have incl : PhaseData.core R z ⊆ U := subset_closure.trans sub
  have axis : circle 0 ∈ (range (torusMap R z))ᶜ := a.source_mem
  have j := (isPathConnected_pathComponentIn axis).joinedIn _
    (mem_pathComponentIn_self axis) _ ku
  exact (j.mono incl).trans b.symm

end PlasmaLean.Circular.Construction.Flow.Persist
