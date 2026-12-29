/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointVacant

/-! # Splitting the reaction histories at fast-alpha conversion -/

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

abbrev ConversionMark := Quadruple × Space

def conversionPhase : Quadruple → State := Renewal.finish ∘ Prod.snd

theorem conversionPhase_meas : Measurable conversionPhase := finish_meas.comp measurable_snd

def inPulse := {z : Quadruple | (conversionPhase z).1 < 10}

theorem inPulse_meas : MeasurableSet inPulse :=
  measurableSet_lt conversionPhase_meas.fst measurable_const

def conversions (Q : Measure Quadruple) := Q.restrict inPulse

def survivors (Q : Measure Quadruple) := Q.restrict inPulseᶜ

theorem conversions_survivors (Q : Measure Quadruple) : conversions Q + survivors Q = Q :=
  Measure.restrict_add_restrict_compl inPulse_meas

def newPhase : ConversionMark → State := redraw ∘ Prod.map conversionPhase id

theorem newPhase_meas : Measurable newPhase :=
  redraw_meas.comp (conversionPhase_meas.prodMap measurable_id)

variable (s : FourTracks D y b P w α)


/-- Under the measured zero fast-alpha initial condition, every
positive-duration alpha segment belongs to an actual reaction. -/
theorem FourTracks.all_fast (d : Regular D) (g : Operation.Cells P M L w)
    (v : ∀ᵐ x, (s.aSystem.u 3).number 0 x = 0) :
    s.joint.map Prod.snd = s.alphas := by
  rw [s.alphaPaths.paths]
  apply Measure.restrict_eq_self_of_ae_mem
  apply ae_of_ae_map (f:=Renewal.launch) launch_meas.aemeasurable (p:=fun z => 0 < z.1)
  rw [s.histories.born,sample_absent v,zero_add]
  exact (clock_interior (y:=s.aSystem) (i:=3) d
    (gross_meas s.aSystem 3 (conversion_meas g b))).mono fun _ h => h.1.1

theorem FourTracks.all_conversions (d : Regular D) (g : Operation.Cells P M L w)
    (v : ∀ᵐ x, (s.aSystem.u 3).number 0 x = 0) :
    (conversions s.joint).map conversionPhase = slowed D s.aSystem b w := by
  let T := {z : Piece | (Renewal.finish z).1 < 10}
  have m : MeasurableSet T := measurableSet_lt finish_meas.fst measurable_const
  change (s.joint.restrict (Prod.snd ⁻¹' T)).map (Renewal.finish ∘ Prod.snd) = _
  rw [← Measure.map_map finish_meas measurable_snd,← Measure.restrict_map measurable_snd m,
    s.all_fast d g v]
  exact fastLost_map s.histories d

theorem FourTracks.all_thermal (d : Regular D) (g : Operation.Cells P M L w)
    (h : Thermal y b P w) (v : ∀ᵐ x, (s.aSystem.u 3).number 0 x = 0) :
    ((conversions s.joint).prod b.ash.law).map newPhase = created D y 3 :=
  redraw_history g h s.chargedEq conversionPhase_meas (s.all_conversions d g v)

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
