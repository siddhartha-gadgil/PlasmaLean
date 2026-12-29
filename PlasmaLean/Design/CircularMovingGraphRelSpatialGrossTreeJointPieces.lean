/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointSpan

/-! # Actual gross-alpha histories with full conversion marginals -/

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


/-- A finite population of positive-duration alpha trajectories.
The physical generation and conversion currents are both recovered
before taking their difference. -/
structure AlphaHistories (D : Set Space) (z : SI.System W) (b : Calibrated)
    (w : ℝ → Space → Mild.Cell) (F : Measure Book)
    (U : Fin 3 → I → Enlarged → ℝ) (μ : Measure Piece) : Prop where
  partition : Renewal.Partition D z 3 F (weight (occupied D z 3 0 10) (common z b w)) μ
  born : μ.map Renewal.launch = sample D z 3 0 + injected D z 3 (conversion b w)
  converted : μ.map Renewal.finish = sample D z 3 10 + slowed D z b w
  motions : ∀ᵐ a ∂μ, FlightSegment z 3 a
  gaussian : Fresh μ U

def pieces (z : SI.System W) (b : Calibrated) (w : ℝ → Space → Mild.Cell) (F : Measure Book) :=
  rounds (common z b w) (whole F) 30

theorem alpha_histories (d : Regular D) (g : Operation.Cells P M L w)
    {A : PhaseMoment.Field Space} (e : Daughter (z.u 3) b P w 4 A κ)
    (p : WeakSDE D z 3 F U) : AlphaHistories D z b w F U (pieces z b w F) := by
  have m : Measurable (common z b w) := hazard_meas z 3 (conversion_meas g b)
  have k := partition_all d p m (hazard_bound z 3 (fun x => (conversion_bounds g b x).2))
  obtain ⟨j,l⟩ := excess d g (z:=z) e
  refine ⟨k,?_,?_,k.tracks d p,fresh d p m 30⟩
  · rw [j,← add_assoc]
    exact k.starts
  rw [l,← add_assoc]
  exact k.exits

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
