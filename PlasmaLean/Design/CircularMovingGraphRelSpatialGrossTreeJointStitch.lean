/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointSound

/-! # Every selected crossing adds one birth and one conversion -/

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

namespace Renewal

variable {D W : Set Space} {y : SI.System W} {i : Fin 4} {F : Measure Book}
    {U : Fin 3 → I → Enlarged → ℝ}

variable {r : State → ℝ} {μ : Measure Piece} {t : ℝ}


/-- Entry and exit carry precisely the same crossing measure. -/
theorem bisect_launch [IsFiniteMeasure μ] (m : Measurable r) :
    (bisect r μ).map launch = μ.map launch + (accepted r μ).map crossing := by
  have l := congrArg (Measure.map launch) (retain (μ:=μ) m)
  rw [Measure.map_add _ _ launch_meas] at l
  rw [bisect,Measure.map_add _ _ launch_meas,Measure.map_add _ _ launch_meas,← l,
    Measure.map_map launch_meas earlier_meas,Measure.map_map launch_meas later_meas,
    Measure.map_map launch_meas measurable_snd,Measure.map_map launch_meas measurable_snd]
  rfl

theorem bisect_finish [IsFiniteMeasure μ] (m : Measurable r) :
    (bisect r μ).map finish = μ.map finish + (accepted r μ).map crossing := by
  have l := congrArg (Measure.map finish) (retain (μ:=μ) m)
  rw [Measure.map_add _ _ finish_meas] at l
  rw [bisect,Measure.map_add _ _ finish_meas,Measure.map_add _ _ finish_meas,← l,
    Measure.map_map finish_meas earlier_meas,Measure.map_map finish_meas later_meas,
    Measure.map_map finish_meas measurable_snd,Measure.map_map finish_meas measurable_snd,
    add_right_comm]
  rfl

theorem bisect_ac [IsFiniteMeasure μ] (m : Measurable r) :
    (bisect r μ).map Prod.fst ≪ μ.map Prod.fst := by
  rw [bisect_fst m]
  have j := congrArg (Measure.map Prod.fst) (retain (μ:=μ) m)
  rw [Measure.map_add _ _ measurable_fst] at j
  intro s h
  rw [add_apply,h,zero_add]
  rw [← j,add_apply,add_eq_zero] at h
  exact h.2

end Renewal
end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
