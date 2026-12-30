/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitObservable

/-! # Exit energies at arbitrary times equal the rational observation supremum -/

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

include p u h e

theorem protected_prefix (m : z ∈ eligible A T a b) :
    ∃ t ∈ Icc a b, z ∈ eligible A T a t ∧
      ∀ s ∈ Icc a t, y.E s (particlePosition z s) = 0 := by
  have c : ContinuousOn (particlePosition z) (Icc a b) :=
    fun s j => ((p.velocity s (window m j).1).mono ((window m).trans inter_subset_left)).continuousWithinAt
  obtain ⟨t,i,j,k⟩ := inside_prefix u h c m.1 m.2.2.2.2.1 m.2.2.2.2.2
  exact ⟨t,i,⟨i.1,(Icc_subset_Icc le_rfl i.2).trans m.2.1,m.2.2.1,
    i.2.trans m.2.2.2.1,m.2.2.2.2.1,j⟩,fun _ r => e _ _ (k _ r)⟩

include o

theorem energy_le (m : z ∈ eligible A T a b) :
    ENNReal.ofReal (particleEnergy i z a) ≤ carried i A T z := by
  obtain ⟨t,i,j,k⟩ := protected_prefix p u h e m
  have c : ContinuousOn (particlePosition z) (Icc a t) := fun s w =>
    ((p.velocity s (window j w).1).mono ((window j).trans inter_subset_left)).continuousWithinAt
  obtain ⟨q,s,g,l,r,x,y⟩ := shorten o c i.1 j.2.2.2.2.1 j.2.2.2.2.2
  have v : z ∈ eligible A T q s :=
    ⟨l.le,(Icc_subset_Icc g.le r.le).trans j.2.1,j.2.2.1.trans g.le,
      r.le.trans j.2.2.2.1,x,y⟩
  apply le_iSup_of_le q
  apply le_iSup_of_le s
  rw [indicator_of_mem v,constant_energy p i.1 ((window j).trans inter_subset_left)
    k q ⟨g.le,(l.trans r).le⟩]

open Mollifier

theorem weighted_test (k : Bornology.IsBounded A) (m : z ∈ eligible A T a b) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ENNReal.ofReal (particleEnergy i z a) ≤
      accrued (weighted i (fraction δ A)) T z := by
  obtain ⟨t,l,j,g⟩ := protected_prefix p u h e m
  exact weighted_step p o k (window j) l.1 j.2.2.2.2.1 j.2.2.2.2.2 g

end SurfaceExit

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
