/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedContactEnds

/-! # An active boundary contact is followed by an exterior passage -/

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

def touch (A : Set Space) (a b : ℝ) : Set Book :=
  {z | a ≤ b ∧ Icc a b ⊆ Icc (z first).1 (z last).1 ∩ I ∧
      particlePosition z a ∈ A ∧ particlePosition z b ∉ A}

theorem active_null (a : Cuts.Regular A) (p : Gross.Tree.Kinetic.Process D y i P)
    (m : t ∈ I) : ∀ᵐ z ∂P, t ∈ Icc (z first).1 (z last).1 → particlePosition z t ∉ frontier A := by
  have l := sample_null a D y i t
  have h : Measurable (fun z => travel z t) := recovered_meas.comp measurable_prodMk_right
  rw [← p.active t m,Measure.map_apply h mark_meas,Measure.restrict_apply (mark_meas.preimage h)] at l
  rw [ae_iff]
  refine measure_mono_null ?_ l
  intro z i
  have q := not_imp.mp i
  exact ⟨not_not.mp q.2,q.1⟩

theorem extend (x : z ∈ touch A a b)
    (m : z ∉ event A) (r : (z last).2.1 ∉ frontier A)
    (s : ∀ t ∈ Icc (z last).1 10, travel z t = z last)
    (h : (10:ℝ) ∈ Icc (z first).1 (z last).1 → particlePosition z 10 ∉ frontier A) :
    ∃ t, z ∈ eligible A I a t := by
  obtain ⟨d,w,l,k⟩ := x
  have i := w (left_mem_Icc.mpr d)
  have n := w (right_mem_Icc.mpr d)
  by_cases f : particlePosition z b ∉ closure A
  · exact ⟨b,d,w.trans inter_subset_right,i.1.1,n.1.2,l,f⟩
  have j : particlePosition z b ∈ frontier A := ⟨not_not.mp f,fun q => k (interior_subset q)⟩
  have lt : a < b := lt_of_le_of_ne d fun q => k (q ▸ l)
  have u : b < (z last).1 := lt_of_le_of_ne n.1.2 fun q => by
    rw [particlePosition,s b ⟨q.ge,n.2.2⟩] at j
    exact r j
  have v : b < 10 := lt_of_le_of_ne n.2.2 fun q => h (q ▸ n.1) (q ▸ j)
  have y : ∃ t ∈ Ioo a (min (z last).1 10), particlePosition z t ∉ closure A := by
    by_contra! no
    exact m ⟨b,⟨i.2.1.trans_lt lt,v⟩,⟨i.1.1.trans_lt lt,u⟩,j,
      (eventually_mem_set.mpr (Ioo_mem_nhds lt (lt_min u v))).mono no⟩
  obtain ⟨t,⟨a,b⟩,j⟩ := y
  exact ⟨t,a.le,Icc_subset_Icc i.2.1 (lt_min_iff.mp b).2.le,i.1.1,(lt_min_iff.mp b).1.le,l,j⟩

end Grazing

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
