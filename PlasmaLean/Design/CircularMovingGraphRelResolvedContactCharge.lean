/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedContactKinetic

/-! # Identification of the measured reading with actual first-hit energies -/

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
variable (p : Gross.Tree.Kinetic.Motion y i z)
    (e : ∀ t x, x ∈ closure A → y.E t x = 0)
include p e

theorem energy_at_hit (m : z ∈ firstHit A a t) :
    particleEnergy i z t = particleEnergy i z a :=
  constant_energy p m.1.1 (m.1.2.1.trans inter_subset_left)
    (fun _ h => e _ _ ((location p m).2 _ h)) t (right_mem_Icc.mpr m.1.1)

theorem leaving_eq (o : IsOpen A) : exitEnergy i A z = leavingEnergy i A z := by
  apply le_antisymm
  · refine iSup_le fun a => iSup_le fun b => iSup_le fun m => ?_
    rw [energy_at_hit p e m]
    exact le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le m.1 le_rfl))
  refine iSup_le fun a => iSup_le fun b => iSup_le fun m => ?_
  obtain ⟨t,_,j⟩ := earliest o p m
  rw [← energy_at_hit p e j]
  exact le_iSup_of_le a (le_iSup_of_le t (le_iSup_of_le j le_rfl))

omit p e in
theorem exit_eq (g : Gross.Tree.Kinetic.Dynamics D y i P)
    (d : P (event A) = 0) (o : Cuts.Regular A) {U : Set Space}
    (u : IsOpen U) (h : closure A ⊆ U) (e : ∀ t x, x ∈ U → y.E t x = 0) :
    exitEnergy i A =ᵐ[P] carried i A I := by
  refine EventuallyEq.trans ?_ (energy_eq g d o u h e)
  filter_upwards [g.motion] with z r
  exact leaving_eq r (fun _ _ j => e _ _ (h j)) o.op

end Grazing

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
