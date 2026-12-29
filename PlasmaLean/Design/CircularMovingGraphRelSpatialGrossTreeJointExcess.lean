/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointInject

/-! # Common intensity lifts the net history law to both gross endpoint laws -/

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


/-- Slowdown events, with their full incoming momentum before thermalization. -/
def slowed (D : Set Space) (z : SI.System W) (b : Calibrated) (w : ℝ → Space → Mild.Cell) :=
  weight (occupied D z 3 0 10) (conversion b w)

/-- The rate used for randomized subdivision. -/
def common (z : SI.System W) (b : Calibrated) (w : ℝ → Space → Mild.Cell) :=
  hazard z 3 (conversion b w)

theorem gross_balance (d : Regular D) (m : Measurable a) (c : ∀ z, 0 ≤ a z)
    (p : ∀ᵐ z ∂box D y i 0 10, 0 ≤ gross y i a z) :
    let X := weight (occupied D y i 0 10) (hazard y i a)
    injected D y i a = created D y i + X ∧
    weight (occupied D y i 0 10) a = removed D y i + X := by
  dsimp only
  have j := (plasma_meas y i).ennreal_ofReal
  have k := (hazard_meas y i m).ennreal_ofReal
  have h := plasma_nonneg d y i 0 10
  unfold injected created removed occupied weight
  rw [← withDensity_mul _ j k,← withDensity_mul _ j m.ennreal_ofReal,
    ← withDensity_add_left (signed_meas y i).ennreal_ofReal,
    ← withDensity_add_left (signed_meas y i).neg.ennreal_ofReal]
  constructor
  · apply withDensity_congr_ae
    filter_upwards [p,h] with x f g using (residual_balance g (c x) f).1
  apply withDensity_congr_ae
  filter_upwards [p,h] with x f g using (residual_balance g (c x) f).2

theorem excess (d : Regular D) (g : Operation.Cells P M L w)
    {A : PhaseMoment.Field Space} (e : Daughter (z.u 3) b P w 4 A κ) :
    let X := weight (occupied D z 3 0 10) (common z b w)
    injected D z 3 (conversion b w) = created D z 3 + X ∧
    slowed D z b w = removed D z 3 + X :=
  gross_balance d (conversion_meas g b) (fun x => (conversion_bounds g b x).1)
    (e.alpha_nonneg (z:=z) g d)

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
