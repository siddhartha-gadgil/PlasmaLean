/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointBorn

/-! # Measurable incident momenta and gates of the calibrated run -/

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

/-- Recover the normalized momentum density from a measured SI population. -/
def incident (y : SI.System W) (i : Fin 4) (z : State) :=
  (ball (0:Space) (y.u i).R).indicator ((y.u i).f z.1 z.2.1) z.2.2 / 10^20

/-- This version of the fuel density is jointly measurable. -/
theorem incident_meas (y : SI.System W) (i : Fin 4) : Measurable (incident y i) := by
  have a : Measurable (fun z : State => (y.u i).f z.1 z.2.1 z.2.2) := by
    have e : Measurable (fun z : State => 1 * (y.u i).f z.1 z.2.1 z.2.2) :=
      plasma_meas y i
    simpa only [one_mul] using e
  have m : Measurable (fun z : State => z.2.2) := measurable_snd.snd
  have e : MeasurableSet {z : State | z.2.2 ∈ ball (0:Space) (y.u i).R} :=
    measurableSet_ball.preimage m
  exact (a.indicator e).div_const _

/-- Agreement holds at each time and position on the accepted fuel cap. -/
theorem incident_ae (h : Thermal y b P a) (g : Operation.Cells P M L a)
    (i : Fin 4) (k : i.castSucc.castSucc = 0 ∨ i.castSucc.castSucc = 1)
    (t : ℝ) (x : Space) :
    Reaction.feed P (a t (SI.light⁻¹ • x)) i.castSucc.castSucc =ᵐ[Reaction.cap]
      fun p => incident y i (t,x,p) := by
  refine ((Mild.physical_fuels P (g.packed t _).fuel le_rfl).fixed _ k).trans ?_
  refine ae_restrict_of_ae ?_
  filter_upwards [h.density i t x] with p e
  change _ = (ball (0:Space) (y.u i).R).indicator ((y.u i).f t x) p / 10^20
  rw [← e]
  ring

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
