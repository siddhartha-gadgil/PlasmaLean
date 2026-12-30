/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphSolidCell

/-! # A solid torus for the trapped component, with its actual labelled boundary -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace Solid

variable {R z S w : ℝ → ℝ → ℝ} {a t u : ℝ} {x y : ℂ}

open TauCeti

/-- A single embedding of the standard solid torus with prescribed open cell,
closed cell, frontier and pointwise boundary labels. -/
def Filled (R z : ℝ → ℝ → ℝ) : Prop :=
  ∃ Φ : SolidTorus → Space, IsClosedEmbedding Φ ∧ Φ '' inside = core R z ∧
    range Φ = closure (core R z) ∧ frontier (core R z) = range (torusMap R z) ∧
    ∀ a t, Φ (SolidTorus.boundaryInclusion (Circle.exp a,Circle.exp t)) = torusMap R z (a,t)

/-- Any bounded, nonempty cell cut out by a positive-radius embedded moving
graph is a solid torus with this very boundary parametrization. -/
theorem solid (e : EmbeddedTorus R z) (pr : ∀ a t, 0 < R a t)
    (cp : IsCompact (closure (core R z))) (ne : (core R z).Nonempty) : Filled R z := by
  obtain ⟨d⟩ := sweep e
  have emb := d.place_cont.isClosedEmbedding (d.place_inj pr)
  have eq := d.exact_image e pr cp ne
  refine ⟨d.place,emb,eq,?_,boundary e cp ne,d.boundary_label e⟩
  rw [← eq,emb.closure_image_eq,inside,SolidTorus.closure_setOf_norm_lt_one,image_univ]

/-- Transport the full statement along a labelled ambient homeomorphism. -/
theorem Filled.move (f : Filled R z) (Ψ : Space ≃ₜ Space)
    (hc : Ψ '' core R z = core S w) (ht : Ψ ∘ torusMap R z = torusMap S w) :
    Filled S w := by
  obtain ⟨Φ,j,h,h',q,e⟩ := f
  refine ⟨Ψ ∘ Φ, Ψ.isClosedEmbedding.comp j,?_,?_,?_,?_⟩
  · rw [image_comp,h,hc]
  · rw [range_comp,h',Ψ.image_closure,hc]
  · rw [← hc,← ht,← Ψ.image_frontier,q,range_comp]
  intro a t
  rw [← ht,Function.comp_apply,e,Function.comp_apply]

/-- Explicitly, the closed trapped region is homeomorphic to the standard
product of the closed unit disk and the circle. -/
theorem Filled.closure_homeomorph (f : Filled R z) :
    Nonempty (SolidTorus ≃ₜ closure (core R z)) := by
  obtain ⟨Φ,j,_,h,_⟩ := f
  rw [← h]
  exact ⟨j.isEmbedding.toHomeomorph⟩

/-- The same witness has open image on the disk interiors. -/
theorem Filled.neighborhood (f : Filled R z) (e : EmbeddedTorus R z) :
    ∃ Φ : SolidTorus → Space, IsSolidTorusNeighborhood (fun u => Φ (0,u)) Φ ∧
      Φ '' inside = core R z ∧ range Φ = closure (core R z) := by
  obtain ⟨Φ,j,h,h',_⟩ := f
  refine ⟨Φ,⟨j.isEmbedding,fun _ => rfl,?_⟩,h,h'⟩
  change IsOpen (Φ '' inside)
  rw [h]
  exact e.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _

end Solid
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
