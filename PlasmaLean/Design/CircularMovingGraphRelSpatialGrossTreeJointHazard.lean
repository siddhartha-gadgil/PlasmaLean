/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRevealed

/-! # The physical conversion rate and the common part of birth and loss -/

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


/-- Per-second loss rate of a fast alpha to the measured ash channel. -/
def conversion (b : Calibrated) (w : ℝ → Space → Mild.Cell) (x : State) :=
  rawGate b (w x.1 (Spatial.back x.2.1)) * (3 * Window.alphaGate x.2.2)

theorem conversion_meas (g : Operation.Cells P M L w) (b : Calibrated) :
    Measurable (conversion b w) := by
  have j : Measurable (fun x : State => rawGate b (w x.1 (Spatial.back x.2.1))) := by
    have e := ((gate_meas g b).comp
      (show Measurable (fun x : State => (x.1,x.2.1)) by fun_prop)).div_const ((10:ℝ)^20)
    simpa [Function.comp_def,strength,Spatial.back,mul_div_cancel_left₀] using e
  exact j.mul (measurable_const.mul
    (Window.alphaGate_smooth.continuous.measurable.comp measurable_snd.snd))

theorem conversion_bounds (g : Operation.Cells P M L w) (b : Calibrated) (x : State) :
    conversion b w x ∈ Icc (0:ℝ) 3 := by
  have j := g.packed x.1 (Spatial.back x.2.1)
  have e : rawGate b (w x.1 (Spatial.back x.2.1)) ∈ Icc (0:ℝ) 1 := by
    rw [← (Operation.cover j).gate b 0]
    exact ((Operation.witness j.nonneg L).theta b).bound 0 _
  have k : Window.alphaGate x.2.2 ∈ Icc (0:ℝ) 1 := (Window.fast 0 le_rfl).input _
  unfold conversion
  exact ⟨mul_nonneg e.1 (mul_nonneg (by norm_num) k.1),
    (mul_le_of_le_one_left (mul_nonneg (by norm_num) k.1) e.2).trans
      (mul_le_of_le_one_right (by norm_num) k.2)⟩

/-- Subtract the net sink already represented in a signed-source
history. At a zero-density point the value has no statistical effect. -/
def residual (f s c : ℝ) : ℝ := max 0 (c - max (-s) 0 / max f 0)

def hazard (y : SI.System W) (i : Fin 4) (a : State → ℝ) (x : State) :=
  residual (plasma y i x) (signed y i x) (a x)

theorem hazard_meas (y : SI.System W) (i : Fin 4) (m : Measurable a) :
    Measurable (hazard y i a) :=
  measurable_const.max (m.sub (((signed_meas y i).neg.max measurable_const).div
    ((plasma_meas y i).max measurable_const)))

theorem hazard_bound (y : SI.System W) (i : Fin 4) (h : ∀ x, a x ≤ 3) (x : State) :
    hazard y i a x ≤ 3 := by
  apply max_le (by norm_num : (0:ℝ) ≤ 3)
  exact (sub_le_self _ (div_nonneg (le_max_right ..) (le_max_right ..))).trans (h _)

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
