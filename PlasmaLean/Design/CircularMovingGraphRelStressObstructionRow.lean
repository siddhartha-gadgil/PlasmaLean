/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionObserved

/-! # Directional momentum balance on all five charged SI channels -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Rel.Kernel Rel.Kernel.Local.Reaction Spatial
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace StressObstruction

open MeteredRun PhaseMoment

/-- The flux of a linear momentum sensor equals the corresponding tensor
row of the physical cell, with the SI speed and number conversions. -/
theorem row {W : Set Space} (u : Cuts.Capped W) {i : Fin 6} {t : ℝ} {z : Space}
    {w : Cell} (h : Matches u.R i (fun y => 10^20 * w y) (u.f t z))
    (vel : u.V = restoreVelocity (Average.V (masses i))) (X Y : Space) :
    ⟪Y,mean u.R (Cuts.transport u.f u.V (innerSL ℝ X)) t z⟫ =
      (10^20 * SI.light) * component i w X Y := by
  have ce : ContDiff ℝ ∞ (innerSL ℝ X) := (innerSL ℝ X).contDiff
  have int := (u.flows ce).slice t z
  rw [mean,← innerSL_apply_apply,← (innerSL ℝ Y).integral_comp_comm int,
    component_eq,← integral_const_mul,PhaseMoment.cap,← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards [h] with p hp
  by_cases q : p ∈ ball (0:Space) u.R
  · rw [indicator_of_mem q] at hp ⊢
    rw [Cuts.transport,vel,restoreVelocity,innerSL_apply_apply,innerSL_apply_apply,
      real_inner_smul_right,real_inner_smul_right,stressTest,← SI.v_eq,← hp]
    change _ = (10^20 * SI.light) * (w (i,p) * (⟪X,p⟫ * ⟪Y,Average.V (masses i) p⟫))
    ring
  rw [indicator_of_notMem q] at hp ⊢
  rw [mul_eq_zero.mp hp |>.resolve_left (by norm_num),zero_mul,mul_zero]

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
