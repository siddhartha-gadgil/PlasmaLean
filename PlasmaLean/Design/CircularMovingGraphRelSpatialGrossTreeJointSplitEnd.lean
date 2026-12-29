/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointPieces

/-! # Separate physical births and conversions from the two endpoint stocks -/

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


def fastBorn (μ : Measure Piece) := μ.restrict {z | 0 < (Renewal.launch z).1}

def fastLost (μ : Measure Piece) := μ.restrict {z | (Renewal.finish z).1 < 10}

theorem fastBorn_map {μ : Measure Piece} (h : AlphaHistories D z b w F U μ)
    (d : Regular D) (g : Operation.Cells P M L w) :
    (fastBorn μ).map Renewal.launch = injected D z 3 (conversion b w) := by
  let E := {z : State | 0 < z.1}
  have m : MeasurableSet E := measurableSet_lt measurable_const measurable_fst
  have k : ∀ᵐ a ∂injected D z 3 (conversion b w), a ∈ E :=
    (clock_interior (y:=z) (i:=3) d (gross_meas z 3 (conversion_meas g b))).mono
      (fun _ a => a.1.1)
  have s : (sample D z 3 0).restrict E = 0 := by
    rw [Measure.restrict_eq_zero,sample,Measure.map_apply
      (f:=Prod.mk (0:ℝ)) (measurable_const.prodMk measurable_id) m]
    simp [E,preimage]
  change (μ.restrict (Renewal.launch ⁻¹' E)).map Renewal.launch = _
  rw [← Measure.restrict_map launch_meas m,h.born,Measure.restrict_add,s,zero_add]
  exact Measure.restrict_eq_self_of_ae_mem k

theorem fastLost_map {μ : Measure Piece} (h : AlphaHistories D z b w F U μ)
    (d : Regular D) : (fastLost μ).map Renewal.finish = slowed D z b w := by
  let E := {z : State | z.1 < 10}
  have m : MeasurableSet E := measurableSet_lt measurable_fst measurable_const
  have k : ∀ᵐ a ∂occupied D z 3 0 10, a ∈ E :=
    (clock_interior (y:=z) (i:=3) d (plasma_meas z 3)).mono (fun _ a => a.1.2)
  have s : (sample D z 3 10).restrict E = 0 := by
    rw [Measure.restrict_eq_zero,sample,Measure.map_apply
      (f:=Prod.mk (10:ℝ)) (measurable_const.prodMk measurable_id) m]
    simp [E,preimage]
  change (μ.restrict (Renewal.finish ⁻¹' E)).map Renewal.finish = _
  rw [← Measure.restrict_map finish_meas m,h.converted,Measure.restrict_add,s,zero_add]
  exact Measure.restrict_eq_self_of_ae_mem ((withDensity_absolutelyContinuous _ _).ae_le k)

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
