/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointArrive

/-! # The energy jump on an actual conversion history -/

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


def before (z : Quadruple) := (conversionPhase z).2.2

def after (z : Converted) := (entryState z.1.1).2.2

theorem before_meas : Measurable before := conversionPhase_meas.snd.snd

theorem after_meas : Measurable after := (entry_meas.comp measurable_fst.fst).snd.snd

/-- Joint law of the entire reaction history up to conversion and
the actual new momentum in the thermal trajectory. -/
theorem momentum :
    q.joint.map (fun z => (z.2.1,after z)) = (Joint.conversions s.joint).prod b.ash.law := by
  refine Eq.trans (Measure.map_congr ?_) q.marked
  filter_upwards [q.contact] with z h
  exact Prod.ext rfl (congrArg (fun x : State => x.2.2) h)

/-- Individual conversions lose between 900 and 7000 keV of particle
kinetic energy. No pathwise conservation at conversion is imposed. -/
def Cooling (z : Converted) :=
  let p := before z.2.1
  let v := after z
  let E := shellK Collision.A
  E p ∈ Ioo 1000 7000 ∧ E v ∈ Icc 0 100 ∧ p ≠ v ∧ E p - E v ∈ Ioo 900 7000

theorem cooling (g : Operation.Cells P M L w) : ∀ᵐ z ∂q.joint, Cooling z := by
  have a := conversion_band g D s.aSystem b
  rw [← q.conversions] at a
  have e : ∀ᵐ z ∂Joint.conversions s.joint, shellK Collision.A (before z) ∈ Ioo 1000 7000 :=
    ae_of_ae_map conversionPhase_meas.aemeasurable a
  have k := Measure.quasiMeasurePreserving_snd (μ:=Joint.conversions s.joint) |>.ae b.ash.support
  rw [← q.prior] at e
  rw [← q.momentum] at k
  filter_upwards [ae_of_ae_map measurable_snd.fst.aemeasurable e,
    ae_of_ae_map (measurable_snd.fst.prodMk after_meas).aemeasurable k] with z f h
  change shellK Collision.A (before z.2.1) ∈ Ioo 1000 7000 at f
  change shellK Collision.A (after z) ∈ Icc 0 100 at h
  refine ⟨f,h,?_,?_,?_⟩
  · intro t
    rw [t] at f
    linarith [f.1,h.2]
  · linarith [f.1,h.2]
  · linarith [f.2,h.1]

end Helium

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
