/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointConverted

/-! # Laboratory time and space match at the fast to thermal transition -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic.Joint
open ProbabilityTheory
open scoped ProbabilityTheory
open Rel.Kernel.Local Rel.Transfer
open Rel.Kernel.Local.Reaction (Outlet takeD takeT outlet_D outlet_T draws)
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic

open Renewal

variable {D W : Set Space} {y z : SI.System W} {i : Fin 4} {P : Parameters} {b : Calibrated}
    {w : ℝ → Space → Mild.Cell} {κ M L : ℝ} {a : State → ℝ}
    {F : Measure Book} {U : Fin 3 → I → Enlarged → ℝ}


variable {A : PhaseMoment.Field Space} {α : Fin 6 → ℝ} {u : Mild.Cell}


-- A conversion mark groups four histories with their Wiener drivers.
set_option synthInstance.maxSize 256


namespace Helium

variable {s : FourTracks D y b P w α} (q : Helium s)


/-- The five paths meeting at the two physical transitions. The
thermal momentum is the new sample on the history space. -/
def Arrival (z : Converted) : Prop :=
  let a := z.2.1
  let t := a.2.2.2
  let x := travel a.2.1.1 t
  Meeting a ∧ Conserved a ∧
  0 < (markOf a.1).1 ∧ (markOf a.1).1 < t ∧ t < 10 ∧
  x.1 = t ∧ entryState z.1.1 = (t,x.2.1,z.2.2) ∧
  travel z.1.1 t = (t,x.2.1,z.2.2) ∧ (exitState z.1.1).1 = 10

include q

theorem segments :
    ∀ᵐ z ∂s.joint, FlightSegment s.aSystem 3 z.2 := by
  have e := s.histories.motions
  rw [← q.all_fast] at e
  exact ae_of_ae_map measurable_snd.aemeasurable e

theorem arrival (d : Regular D) : ∀ᵐ z ∂q.joint, Arrival z := by
  have x := birth_contact d q.thermal
  rw [q.thermal_started] at x
  have j := x.and q.ends
  rw [← q.paths] at j
  filter_upwards [q.contact,q.inherited (s.realized d).2,q.inherited q.segments,
    ae_of_ae_map measurable_fst.aemeasurable j] with z h c a e
  have v : (conversionPhase z.2.1).1 = z.2.1.2.2.2 := a.stop
  change entryState z.1.1 = ((conversionPhase z.2.1).1,(conversionPhase z.2.1).2.1,z.2.2) at h
  rw [v] at h
  change (0 < (entryState z.1.1).1 ∧ (entryState z.1.1).1 < (exitState z.1.1).1 ∧
    (exitState z.1.1).1 ≤ 10 ∧ travel z.1.1 (entryState z.1.1).1 = entryState z.1.1) ∧ _ at e
  have b := e.2
  rw [h,b] at e
  exact ⟨c.1,c.2,c.1.1,c.1.2.2.2.2.2.2.2.2.2.1,e.1.2.1,a.stop,h,e.1.2.2.2,b⟩

theorem persists (d : Regular D) :
    ∀ᵐ z ∂survivors s.joint, Meeting z ∧ Conserved z ∧ z.2.2.2 = 10 := by
  filter_upwards [ae_restrict_of_ae (s.realized d).2,ae_restrict_of_ae q.segments,
    ae_restrict_mem inPulse_meas.compl] with z c a k
  have e : ¬ (Renewal.finish z.2).1 < 10 := k
  rw [a.stop] at e
  exact ⟨c.1,c.2,le_antisymm a.life.2.2.2 (not_lt.mp e)⟩

end Helium

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
