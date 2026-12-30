/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitHeatCut

/-! # Physical meaning of the maximal escape energy -/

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

variable {U : Set Space}
variable (p : Gross.Tree.Kinetic.Motion y i z)
    (o : IsOpen A) (u : IsOpen U) (h : closure A ⊆ U)
    (e : ∀ t x, x ∈ U → y.E t x = 0)

def exitsAt (A : Set Space) (z : Book) (a t : ℝ) :=
  a ≤ t ∧ particlePosition z t ∉ A ∧
    ∀ s ∈ Ico a t, particlePosition z s ∈ A

include p o u h e

theorem reading_eq :
    carried i A T z =
      ⨆ (a : ℝ) (b : ℝ) (_ : z ∈ eligible A T a b),
        ENNReal.ofReal (particleEnergy i z a) := by
  apply le_antisymm
  · refine iSup_le fun q => iSup_le fun s => ?_
    by_cases r : z ∈ eligible A T q s
    · rw [indicator_of_mem r]
      exact le_iSup_of_le q (le_iSup_of_le s (le_iSup_of_le r le_rfl))
    rw [indicator_of_notMem r]
    exact zero_le
  exact iSup_le fun _ => iSup_le fun _ => iSup_le fun m => energy_le p o u h e m

theorem first_energy (m : z ∈ eligible A T a b) :
    ∃ t ∈ Icc a b, exitsAt A z a t ∧
      particleEnergy i z t = particleEnergy i z a ∧
      ENNReal.ofReal (particleEnergy i z t) ≤ carried i A T z := by
  obtain ⟨s,r,j,v⟩ := protected_prefix p u h e m
  have c : ContinuousOn (particlePosition z) (Icc a s) :=
    fun t ht => ((p.velocity t (window j ht).1).mono ((window j).trans inter_subset_left)).continuousWithinAt
  have t := isCompact_Icc.of_isClosed_subset
    (c.preimage_isClosed_of_isClosed isClosed_Icc o.isClosed_compl) inter_subset_left
  obtain ⟨q,⟨w,n⟩,g⟩ := t.exists_isLeast ⟨s,right_mem_Icc.mpr r.1,
    fun l => j.2.2.2.2.2 (subset_closure l)⟩
  have l := constant_energy p r.1 ((window j).trans inter_subset_left) v q w
  refine ⟨q,⟨w.1,w.2.trans r.2⟩,⟨w.1,n,?_⟩,l,l.symm ▸ energy_le p o u h e m⟩
  intro x a
  by_contra b
  exact a.2.not_ge (g ⟨⟨a.1,a.2.le.trans w.2⟩,b⟩)

end SurfaceExit

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
