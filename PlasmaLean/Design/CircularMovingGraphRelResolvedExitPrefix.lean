/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitWeight

/-! # A strict exit has a prefix entirely in the protected set -/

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
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
open MeasureTheory.Measure
namespace SurfaceExit
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ} {δ a b t : ℝ}

open Gross.Cone

theorem inside_prefix {U : Set Space} (o : IsOpen U) (h : closure A ⊆ U)
    {f : ℝ → Space} (c : ContinuousOn f (Icc a b))
    (d : a ≤ b) (l : f a ∈ A) (r : f b ∉ closure A) :
    ∃ t ∈ Icc a b, f t ∉ closure A ∧ ∀ s ∈ Icc a t, f s ∈ U := by
  by_cases j : ∀ s ∈ Icc a b, f s ∈ U
  · exact ⟨b,right_mem_Icc.mpr d,r,j⟩
  push Not at j
  obtain ⟨s,i,y⟩ := j
  obtain ⟨u,⟨m,(n : f u ∉ U)⟩,g⟩ :=
    (isCompact_Icc.of_isClosed_subset (c.preimage_isClosed_of_isClosed
      isClosed_Icc o.isClosed_compl) inter_subset_left).exists_isLeast ⟨s,i,y⟩
  have v : a ≠ u := fun e => n (e ▸ h (subset_closure l))
  have p : ∃ t ∈ Ico a u, f t ∉ closure A := by
    by_contra! e
    have k : MapsTo f (Ico a u) (closure A) := fun _ x => e _ x
    have b' : ContinuousOn f (closure (Ico a u)) := by
      rw [closure_Ico v]
      exact c.mono (Icc_subset_Icc le_rfl m.2)
    have q := k.closure_of_continuousOn b'
    rw [closure_closure,closure_Ico v] at q
    exact n (h (q (right_mem_Icc.mpr m.1)))
  obtain ⟨t,i,x⟩ := p
  refine ⟨t,⟨i.1,i.2.le.trans m.2⟩,x,?_⟩
  intro s y
  by_contra z
  exact (not_lt_of_ge (g ⟨⟨y.1,(y.2.trans i.2.le).trans m.2⟩,z⟩)) (y.2.trans_lt i.2)

end SurfaceExit

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
