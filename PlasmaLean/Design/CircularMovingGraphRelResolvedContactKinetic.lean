/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedContactAgreement

/-! # First boundary contacts and the kinetic energy carried at those instants -/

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
namespace Grazing
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ} {δ a b t : ℝ}

variable {f g : ℝ → Space} {v : Space}

open SurfaceExit

def firstHit (A : Set Space) (a t : ℝ) : Set Book :=
  {z | z ∈ touch A a t ∧ ∀ s ∈ Ico a t, particlePosition z s ∈ A}

def exitEnergy (i : Fin 4) (A : Set Space) (z : Book) : ℝ≥0∞ :=
  ⨆ (a : ℝ) (t : ℝ) (_ : z ∈ firstHit A a t), ENNReal.ofReal (particleEnergy i z t)

theorem earliest (o : IsOpen A) (p : Gross.Tree.Kinetic.Motion y i z)
    (m : z ∈ touch A a b) :
    ∃ t ∈ Icc a b, z ∈ firstHit A a t := by
  obtain ⟨d,w,l,k⟩ := m
  have c : ContinuousOn (particlePosition z) (Icc a b) :=
    fun t ht => ((p.velocity t (w ht).1).mono (w.trans inter_subset_left)).continuousWithinAt
  have t := isCompact_Icc.of_isClosed_subset
    (c.preimage_isClosed_of_isClosed isClosed_Icc o.isClosed_compl) inter_subset_left
  obtain ⟨q,⟨i,n⟩,g⟩ := t.exists_isLeast ⟨b,right_mem_Icc.mpr d,k⟩
  refine ⟨q,i,⟨i.1,(Icc_subset_Icc le_rfl i.2).trans w,l,n⟩,?_⟩
  intro x r
  by_contra v
  exact r.2.not_ge (g ⟨⟨r.1,r.2.le.trans i.2⟩,v⟩)

theorem location (p : Gross.Tree.Kinetic.Motion y i z) (m : z ∈ firstHit A a t) :
    particlePosition z t ∈ frontier A ∧ ∀ s ∈ Icc a t, particlePosition z s ∈ closure A := by
  obtain ⟨⟨d,w,l,k⟩,r⟩ := m
  have h : MapsTo (particlePosition z) (Ico a t) A := fun _ i => r _ i
  have n := closure_Ico (lt_of_le_of_ne d fun e => k (e ▸ l)).ne
  have c : ContinuousOn (particlePosition z) (closure (Ico a t)) := by
    rw [n]
    exact fun s ht => ((p.velocity s (w ht).1).mono (w.trans inter_subset_left)).continuousWithinAt
  have e := h.closure_of_continuousOn c
  rw [n] at e
  exact ⟨⟨e (right_mem_Icc.mpr d),fun j => k (interior_subset j)⟩,fun _ j => e j⟩

end Grazing

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
