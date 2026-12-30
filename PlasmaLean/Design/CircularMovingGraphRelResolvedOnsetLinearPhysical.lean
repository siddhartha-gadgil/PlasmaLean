/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetLinearPrice

/-! # Explicit physical coefficient using the electric projection -/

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


theorem electric_projection : ‖project‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
  intro A
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [select.coeFn_compLpL A] with z h
  rw [project,h,select_norm]
  exact readE_bound _

theorem linearPrice_le (b : Family J x (chargeUnit ε) M 10) (w Λ L : ℝ) :
    linearPrice b w Λ L ≤
      (pressureUnit * SI.light^3 / 2) * (linearBound b w Λ L)^2 := by
  have g := linearBound_nonneg b w Λ L
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num [pressureUnit,Fusion.keV,SI.light])
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left g electric_projection) _

theorem uniform_joules (r : Measurement d) (ht : t ∈ Icc (0:ℝ) 10) :
    electricJoules d t ≤
      (pressureUnit * SI.light^3 / 2) * (linearBound b w Λ L * t)^2 := by
  rw [mul_pow,← mul_assoc]
  exact (electric_linear r ht).trans
    (mul_le_mul_of_nonneg_right (linearPrice_le _ _ _ _) (sq_nonneg _))

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
