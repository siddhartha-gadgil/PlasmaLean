/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetLinearField

/-! # Uniform early electric energy bound in joules -/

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


def linearPrice (b : Family J x (chargeUnit ε) M 10) (w Λ L : ℝ) :=
  (pressureUnit * SI.light^3 / 2) * (‖project‖ * linearBound b w Λ L)^2

theorem linearPrice_nonneg (b : Family J x (chargeUnit ε) M 10) (w Λ L : ℝ) :
    0 ≤ linearPrice b w Λ L :=
  mul_nonneg (by norm_num [pressureUnit,Fusion.keV,SI.light]) (sq_nonneg _)

/-- Uniform in the angular strengths at a common launch. In particular
a growing quartic coefficient cannot persist on a uniform time window. -/
theorem electric_linear (r : Measurement d) (ht : t ∈ Icc (0:ℝ) 10) :
    electricJoules d t ≤ linearPrice b w Λ L * t^2 := by
  let U := field v d.width d.length
  let A := forced U (fun s => -d.evolution.J s) t
  have m : ‖project A‖ ≤ ‖project‖ * (linearBound b w Λ L * t) := by
    have h : ‖project (A-U)‖ ≤ ‖project‖ * (linearBound b w Λ L * t) :=
      (project.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (field_linear r ht) (norm_nonneg _))
    rwa [map_sub,show project U = 0 from launch_magnetic d,sub_zero] at h
  rw [electricJoules,← projection_integral]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) m 2)
    (by norm_num [pressureUnit,Fusion.keV,SI.light] :
      0 ≤ pressureUnit * SI.light^3 / 2)).trans_eq ?_
  unfold linearPrice
  ring

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
