/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetLinearPhysical
public import PlasmaLean.Design.CircularMovingGraphRelResolvedMeasured

/-! # Current control by the excess over the two radial histories -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset


open SheetRun Column

theorem sharp_zero (q : Fin 6 → ℝ) (x : Zone v.a c 1) (y : Zone v.a c 0.9)
    (Λ t : ℝ) (a : Space) : cellFlow masses q (sharpCells x y Λ t a) = 0 := by
  unfold sharpCells
  split
  · exact radial_zero masses_pos _ (inventory x).radial ((inventory x).cell_ae t)
  split
  · exact radial_zero masses_pos _ (inventory y).radial ((inventory y).cell_ae t)
  rw [cellFlow]
  apply integral_eq_zero_of_ae
  filter_upwards [Lp.coeFn_zero ℝ 1 Species.μ] with p hp
  rw [hp,Pi.zero_apply,zero_smul]
  rfl

theorem flow_excess (q : Fin 6 → ℝ) (u v : Cell) (h : cellFlow masses q v = 0) :
    cellFlow masses q (u-v) = cellFlow masses q u := by
  have a : cellFlow masses q (u-v) = cellFlow masses q u - cellFlow masses q v := by
    unfold cellFlow
    rw [← integral_sub (flow_int masses_pos q u) (flow_int masses_pos q v)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub u v] with p hp
    rw [hp,Pi.sub_apply,sub_smul]
  rwa [h,sub_zero] at a

theorem square_cap (e : ℝ) (u v : Cell) (h : cellFlow masses (charges e) v = 0)
    {B : ℝ} (c : ‖u‖ ≤ B) :
    ‖cellFlow masses (charges e) u‖^2 ≤ B*‖charges e‖^2 * ‖u-v‖ := by
  have a := (flow_cap e u).trans (mul_le_mul_of_nonneg_right c (norm_nonneg _))
  have b := flow_cap e (u-v)
  rw [flow_excess _ _ _ h] at b
  rw [sq]
  exact (mul_le_mul a b (norm_nonneg _) ((norm_nonneg _).trans a)).trans_eq (by ring)

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
