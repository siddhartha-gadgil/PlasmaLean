/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastMesh
public import PlasmaLean.Design.CircularMovingGraphRelMatchedImbalanceKernel

/-! # Disjoint measurable cells for a finite ball cover -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

namespace Fast
open Mollifier.Residual
variable {R r h : ℝ} {O : Set Space} {Z : Finset Space} {E : Space → Set Space}


theorem pieces (Z : Finset Space) (r : ℝ) :
    ∃ E : Space → Set Space, (∀ i ∈ Z, MeasurableSet (E i) ∧ E i ⊆ ball i r) ∧
      (Z : Set Space).PairwiseDisjoint E ∧
      (⋃ i ∈ Z, E i) = ⋃ i ∈ Z, ball i r := by
  classical
  induction Z using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅,by simp⟩
  | @insert i Z hi ih =>
    obtain ⟨E,m,d,t⟩ := ih
    let D := ⋃ j ∈ Z, E j
    let B := ball i r \ D
    let F := fun j => if j = i then B else E j
    have a : F i = B := ite_eq_left rfl
    have k (j) (u : j ∈ Z) : F j = E j := ite_eq_right (by rintro rfl; contradiction)
    have e : MeasurableSet D :=
      Z.measurableSet_biUnion (fun j u => (m j u).1)
    refine ⟨F,?_,?_,?_⟩
    · intro j u
      rcases Finset.mem_insert.mp u with s|s
      · rw [s,a]
        exact ⟨measurableSet_ball.diff e,sdiff_subset⟩
      rw [k j s]
      exact m j s
    · rw [Finset.coe_insert,pairwiseDisjoint_insert]
      refine ⟨d.mono_on (fun j u => (k j u).le),?_⟩
      intro j u _
      rw [a,k j u]
      exact disjoint_left.mpr fun z h g => h.2 (mem_biUnion u g)
    rw [Finset.set_biUnion_insert,Finset.set_biUnion_insert,a,
      show (⋃ j ∈ Z, F j) = D from iUnion₂_congr k,← t]
    exact sdiff_union_self

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
