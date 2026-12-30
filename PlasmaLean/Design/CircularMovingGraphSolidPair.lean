/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphSolidProduct
public import PlasmaLean.Design.CircularMovingGraphAxisAuditPair

/-! # Two actual nested analytic solid tori in the same vessel -/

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

/-- The two labelled solid tori attached to a pair of simultaneous readings. -/
def SolidPair {P : Poly} (s o : InteriorSeed P) (B : Space → Space) (U : Set Space) : Prop :=
  ∃ R z S w, Solid.Filled R z ∧ Solid.Filled S w ∧ s.RealizedTorus B R z ∧ o.RealizedTorus B S w ∧
    Disjoint (range (torusMap R z)) (range (torusMap S w)) ∧
    range (torusMap R z) ⊆ U ∧ range (torusMap S w) ⊆ U ∧
    closure (core R z) ⊆ core S w ∧ range (torusMap R z) ⊆ core S w ∧
    core R z ⊂ core S w ∧ closure (core S w) ⊆ U ∧
    mirrorAxis ⊆ core R z ∧ mirrorAxis ⊆ core S w ∧
    Reading R z s.ι ∧ Reading S w o.ι ∧
    ∀ μ φ ψ : ℝ, 0 < μ →
      EmbeddedCurrentFreeTransform μ B {⟨R,z,s.ι,φ⟩,⟨S,w,o.ι,ψ⟩} 0 (1/3)

variable {P : Poly} {s o : InteriorSeed P} {B : Space → Space} {U : Set Space}

/-- Forget only the disk extensions. -/
theorem SolidPair.pair (f : SolidPair s o B U) : Pair s o B U := by
  obtain ⟨R,z,S,w,_,_,h⟩ := f
  exact ⟨R,z,S,w,h⟩

/-- The same two analytic tori bound solid tori. The unit circle lies in both
open cells and both closures are bounded by the vessel hypothesis. -/
theorem Pair.solid (h : Pair s o B U) (b : Bornology.IsBounded U) : SolidPair s o B U := by
  obtain ⟨R,z,S,w,f⟩ := h
  refine ⟨R,z,S,w,?_,?_,f⟩
  · obtain ⟨i,_,_,_,_,inside,_,_,outer,a,_⟩ := f
    have sub : core R z ⊆ U :=
      (subset_closure.trans inside).trans (subset_closure.trans outer)
    exact Solid.solid i.emb i.field.R_pos (b.subset sub).isCompact_closure
      ⟨_,a ⟨0,⟨neg_nonpos.mpr pi_pos.le,pi_pos.le⟩,rfl⟩⟩
  obtain ⟨_,j,_,_,_,_,_,_,outer,_,a,_⟩ := f
  exact Solid.solid j.emb j.field.R_pos (b.subset (subset_closure.trans outer)).isCompact_closure
    ⟨_,a ⟨0,⟨neg_nonpos.mpr pi_pos.le,pi_pos.le⟩,rfl⟩⟩

end AxisAudit
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
