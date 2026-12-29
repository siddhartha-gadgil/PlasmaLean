/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointActive

/-! # The exact phase occupation survives every accepted split -/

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


theorem alive_bisect [IsFiniteMeasure μ] (m : Measurable r) (t : ℝ) :
    alive (bisect r μ) t = alive μ t := by
  have a := congrArg (fun ν => alive ν t) (retain (μ:=μ) m)
  rw [alive_add] at a
  rw [bisect,alive_add,alive_add,← a,add_assoc]
  congr 1
  rw [alive_map _ earlier_meas (fun _ => rfl),alive_map _ later_meas (fun _ => rfl),
    alive_map _ measurable_snd (fun _ => rfl),Measure.restrict_congr_set (earlier_alive m t),
    Measure.restrict_congr_set (later_alive m t),
    ← Measure.restrict_restrict (prior_meas t).compl,
    ← Measure.restrict_restrict (prior_meas t),add_comm,
    ← Measure.map_add _ _ measurable_snd.fst,Measure.restrict_add_restrict_compl (prior_meas t)]

theorem phase_at (t : ℝ) :
    (μ.restrict (live t)).map (atTime t) =
      (alive μ t).map (fun z => travel z.1 t) := by
  have k : Measurable (fun z : Enlarged => travel z.1 t) :=
    recovered_meas.comp (measurable_fst.prodMk measurable_const)
  rw [alive,Measure.map_map k measurable_fst]
  rfl

end Renewal
end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
