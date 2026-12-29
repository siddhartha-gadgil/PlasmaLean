/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphSolidCenter
public import PlasmaLean.Design.CircularMovingGraphSolidPair

/-! # The same geometric centre line for both bounded analytic tori -/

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
namespace AxisAudit

/-- The two labelled analytic solid tori, with both centre lines specified. -/
def CenteredPair {P : Poly} (s o : InteriorSeed P) (B : Space → Space) (U : Set Space) : Prop :=
  ∃ R z S w, Solid.Centered R z ∧ Solid.Centered S w ∧ s.RealizedTorus B R z ∧ o.RealizedTorus B S w ∧
    Disjoint (range (torusMap R z)) (range (torusMap S w)) ∧
    range (torusMap R z) ⊆ U ∧ range (torusMap S w) ⊆ U ∧
    closure (core R z) ⊆ core S w ∧ range (torusMap R z) ⊆ core S w ∧
    core R z ⊂ core S w ∧ closure (core S w) ⊆ U ∧
    mirrorAxis ⊆ core R z ∧ mirrorAxis ⊆ core S w ∧
    Reading R z s.ι ∧ Reading S w o.ι ∧
    ∀ μ φ ψ : ℝ, 0 < μ →
      EmbeddedCurrentFreeTransform μ B {⟨R,z,s.ι,φ⟩,⟨S,w,o.ι,ψ⟩} 0 (1/3)

variable {P : Poly} {s o : InteriorSeed P} {B : Space → Space} {U : Set Space}

/-- The embeddings can both be required to restrict to the unit circle itself. -/
theorem Pair.centered (h : Pair s o B U) (b : Bornology.IsBounded U) : CenteredPair s o B U := by
  obtain ⟨R,z,S,w,f⟩ := h
  refine ⟨R,z,S,w,?_,?_,f⟩
  · obtain ⟨i,_,_,_,_,inside,_,_,outer,a,_⟩ := f
    have sub : core R z ⊆ U :=
      (subset_closure.trans inside).trans (subset_closure.trans outer)
    exact Solid.centered i.emb i.field.R_pos (b.subset sub).isCompact_closure a
  obtain ⟨_,j,_,_,_,_,_,_,outer,_,a,_⟩ := f
  exact Solid.centered j.emb j.field.R_pos (b.subset (subset_closure.trans outer)).isCompact_closure a

/-- All the previous conclusions on those same four coordinate functions. -/
theorem CenteredPair.solid (h : CenteredPair s o B U) : SolidPair s o B U := by
  obtain ⟨R,z,S,w,i,j,f⟩ := h
  exact ⟨R,z,S,w,i.filled,j.filled,f⟩

end AxisAudit
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
