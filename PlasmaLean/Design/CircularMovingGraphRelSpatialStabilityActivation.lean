/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityEstimate

/-! # Lipschitz control of the actual deposited alpha power -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

open Pulse SheetRun
namespace Stability


open Rel.Transfer

variable {s : Sensors} {P : Parameters} {u w : Cell} {L : ℝ}

def alphaCost (s : Sensors) (b : Calibrated) : ℝ≥0 :=
  (s.w.Ptr_reg s.band).lip.choose + (s.theta b).L * 105000

def gatedAlpha (s : Sensors) (b : Calibrated) (u : Cell) :=
  (s.theta b).value 0 u * s.w.Ptr u

/-- This scalar is the physical deposition meter on every covered
cell, including across the zero-activation transition. -/
theorem gatedAlpha_eq (d : Operation.Covered P s L u) (b : Calibrated) :
    gatedAlpha s b u = Operation.deposit b u := by
  unfold gatedAlpha Operation.deposit
  rw [← d.gate b 0]
  by_cases n : (s.theta b).value 0 u = 0
  · rw [n,zero_mul,zero_mul]
  rw [(s.w.transfer_eq (s.live b n)).2.1,← s.raw_deposit d.box d.band,
    ← s.raw_fast d.box d.band,Sensors.deposited,sub_add_cancel]

theorem gatedAlpha_lip (s : Sensors) (b : Calibrated) :
    LipschitzWith (alphaCost s b) (gatedAlpha s b) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  let f := (s.theta b).value 0
  let g : Cell → ℝ := s.w.Ptr
  have a : ‖f u‖ ≤ 1 := (Real.norm_of_nonneg ((s.theta b).bound 0 u).1).trans_le
    ((s.theta b).bound 0 u).2
  have c : ‖g v‖ ≤ 105000 :=
    (Real.norm_of_nonneg (s.w.transfer_bounds s.band v).2.2.1).trans_le
      (s.w.transfer_bounds s.band v).2.2.2
  have d : ‖f u - f v‖ ≤ ((s.theta b).L:ℝ) * ‖u-v‖ :=
    ((s.theta b).lip 0).norm_sub_le _ _
  have e : ‖g u - g v‖ ≤ ((s.w.Ptr_reg s.band).lip.choose:ℝ) * ‖u-v‖ :=
    ((s.w.Ptr_reg s.band).lip.choose_spec 0).norm_sub_le _ _
  rw [dist_eq_norm,dist_eq_norm]
  change ‖f u*g u - f v*g v‖ ≤ _
  rw [show f u*g u-f v*g v = f u*(g u-g v)+(f u-f v)*g v by ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul]
  refine (add_le_add (mul_le_mul a e (norm_nonneg _) zero_le_one)
    (mul_le_mul d c (norm_nonneg _) (by positivity))).trans_eq ?_
  rw [alphaCost,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat]
  ring

theorem alpha_lip (d : Operation.Covered P s L u) (e : Operation.Covered P s L w)
    (b : Calibrated) :
    |Operation.deposit b u - Operation.deposit b w| ≤ (alphaCost s b : ℝ)*‖u-w‖ := by
  rw [← gatedAlpha_eq d,← gatedAlpha_eq e,← Real.norm_eq_abs]
  exact (gatedAlpha_lip s b).norm_sub_le _ _

theorem event_lip (d : Operation.Covered P s L u) (e : Operation.Covered P s L w)
    (b : Calibrated) :
    |Operation.events b P u - Operation.events b P w| ≤ (cost s b P 1 : ℝ)*‖u-w‖ := by
  have a := (reading_lip (observable_one P) s b).norm_sub_le u w
  rw [reading_eq d,reading_eq e,Real.norm_eq_abs] at a
  exact a

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
