/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetElectric

/-! # The quartic coefficient of electric field energy in joules -/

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

variable (d : BalancedPulse b W S w Λ L F hi rate)

/-- Full electric energy in physical units, before restriction to
any observation region. The winding adds no electric component. -/
def electricJoules (t : ℝ) :=
  (pressureUnit * SI.light^3 / 2) *
    ∫ z, ‖readE (forced (field v d.width d.length) (fun s => -d.evolution.J s) t z)‖^2

theorem quartic (h : CurrentSlope d.evolution.J (current₀ d) B) :
    Tendsto (fun t : ℝ => electricJoules d t / t^4) (𝓝[>] 0)
      (𝓝 (pressureUnit * SI.light^3 * ‖B‖^2 / 8)) := by
  have a := ((electric_quadratic d h).norm.pow 2).const_mul (pressureUnit * SI.light^3 / 2)
  rw [norm_smul,norm_neg,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹),
    show pressureUnit * SI.light^3 / 2 * ((2:ℝ)⁻¹ * ‖B‖)^2 =
      pressureUnit * SI.light^3 * ‖B‖^2 / 8 by ring] at a
  apply a.congr'
  filter_upwards with t
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (t^2)⁻¹),electricJoules,
    ← projection_integral,mul_pow,inv_pow,← pow_mul]
  norm_num
  ring

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
