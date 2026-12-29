/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedContactWitness

/-! # First contacts and strict exits agree almost surely -/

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

/-- Histories with a first exit, whether or not the trajectory continues
strictly outside the closed region. -/
def departures (A : Set Space) : Set Book := {z | ∃ a b, z ∈ touch A a b}

def leavingEnergy (i : Fin 4) (A : Set Space) (z : Book) : ℝ≥0∞ :=
  ⨆ (a : ℝ) (b : ℝ) (_ : z ∈ touch A a b), ENNReal.ofReal (particleEnergy i z a)

theorem of_eligible (h : z ∈ eligible A I a b) : z ∈ touch A a b :=
  ⟨h.1,SurfaceExit.window h,h.2.2.2.2.1,fun m => h.2.2.2.2.2 (subset_closure m)⟩

theorem agreement (p : Gross.Tree.Kinetic.Dynamics D y i P)
    (d : P (event A) = 0) (o : Cuts.Regular A) :
    ∀ᵐ z ∂P, ∀ a b, z ∈ touch A a b → ∃ t, z ∈ eligible A I a t := by
  have b : ∀ᵐ z ∂P, z ∉ event A := by
    rw [ae_iff]
    simp only [not_not]
    exact d
  filter_upwards [b,ends_null o p.toProcess,p.histories,
    active_null o p.toProcess (show (10:ℝ) ∈ I by norm_num [I])] with z r e q h
  exact fun _ _ j => extend j r e q.2.2.2.2.1 h

theorem departures_eq (p : Gross.Tree.Kinetic.Dynamics D y i P)
    (d : P (event A) = 0) (o : Cuts.Regular A) :
    departures A =ᵐ[P] passages A I := by
  filter_upwards [agreement p d o] with z q
  constructor
  · rintro ⟨a,b,m⟩
    obtain ⟨t,k⟩ := q a b m
    exact ⟨a,t,k.1,SurfaceExit.window k,k.2.2.2.2⟩
  rintro ⟨a,b,h,m,l,k⟩
  exact ⟨a,b,h,m,l,fun r => k (subset_closure r)⟩

theorem energy_eq (p : Gross.Tree.Kinetic.Dynamics D y i P)
    (d : P (event A) = 0) (o : Cuts.Regular A) {U : Set Space}
    (u : IsOpen U) (h : closure A ⊆ U) (e : ∀ t x, x ∈ U → y.E t x = 0) :
    leavingEnergy i A =ᵐ[P] carried i A I := by
  filter_upwards [agreement p d o,p.motion] with z q w
  have l := reading_eq (T:=I) w o.op u h e
  rw [l,leavingEnergy]
  apply le_antisymm
  · refine iSup_le fun a => iSup_le fun b => iSup_le fun m => ?_
    obtain ⟨t,k⟩ := q a b m
    exact le_iSup_of_le a (le_iSup_of_le t (le_iSup_of_le k le_rfl))
  refine iSup_le fun a => iSup_le fun b => iSup_le fun m => ?_
  exact le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le (of_eligible m) le_rfl))

end Grazing

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
