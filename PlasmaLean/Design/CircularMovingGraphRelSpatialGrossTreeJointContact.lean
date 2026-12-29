/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointConservation

/-! # Meeting on the physical trajectories at the reaction time -/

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

variable {P : Parameters} {u : Mild.Cell} {M L : ℝ} {b : Calibrated}
    {D W : Set Space} {y : SI.System W} {i : Fin 4} {a : ℝ → Space → Mild.Cell}

variable {F G : Measure Book} {R : Measure Linked} {m : Measure Mark}
    {U V : Fin 3 → I → Enlarged → ℝ}

/-- A particle lost before terminal censoring has its exit value at
the removal time on the continuous trajectory, not just at stamp ten. -/
theorem contact (p : WeakSDE D y i F U) :
    ∀ᵐ z ∂terminated F, (exitState z.1).1 < 10 ∧
      travel z.1 (exitState z.1).1 = exitState z.1 := by
  have e := p.toProcess.histories
  rw [← p.projection] at e
  filter_upwards [ae_restrict_mem (measurableSet_lt (exit_meas.comp measurable_fst).fst
    measurable_const),ae_restrict_of_ae (ae_of_ae_map measurable_fst.aemeasurable e)] with z m h
  have l : (exitState z.1).1 < 10 := m
  exact ⟨l,h.2.2.2.2.1 _ ⟨le_rfl,l.le⟩⟩

/-- At the event time, both sampled histories reach exactly the same
physical position, with the specified incident momenta. -/
theorem Participants.contact (j : Participants F G m R)
    (p : WeakSDE D y 0 F U) (q : WeakSDE D y 1 G V) :
    ∀ᵐ z ∂R, z.1.1.1 < 10 ∧ travel z.1.2.1 z.1.1.1 = phaseD z.1.1 ∧
      travel z.2.1 z.1.1.1 = phaseT z.1.1 := by
  have e := Joint.contact p
  have f := Joint.contact q
  rw [← j.deuterium] at e
  rw [← j.tritium] at f
  filter_upwards [j.endpoints,ae_of_ae_map measurable_fst.snd.aemeasurable e,
    ae_of_ae_map measurable_snd.aemeasurable f] with z h r s
  change (phaseD z.1.1).1 < 10 ∧ travel z.1.2.1 (phaseD z.1.1).1 = phaseD z.1.1 ∧
    travel z.2.1 (phaseT z.1.1).1 = phaseT z.1.1
  rw [h.1,h.2]
  exact ⟨r.1,r.2,s.2⟩

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
