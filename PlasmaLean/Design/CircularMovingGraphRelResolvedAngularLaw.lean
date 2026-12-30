/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularSimultaneous

/-! # Exact positive electric response of every measured ten-second evolution -/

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
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}

open LaunchStress

variable (d : BalancedPulse b W S w Λ L F hi rate)



/-- Statements at one finite launch. The global lower and upper bounds
are uniform over the entire quadrant of trial rates. The directional
bound is uniform on each bounded rectangle. Only the selected evolution
is used in the two early-time laws. -/
structure ElectricLaw (d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)) : Prop where
  slope : CurrentSlope d.evolution.J (current₀ d) (affine d (α 0) (α 2))
  nonzero : affine d (α 0) (α 2) ≠ 0
  positive : 0 < coefficient d (α 0) (α 2)
  limit : Tendsto (fun t => electricJoules d t / t^4) (𝓝[>] 0)
    (𝓝 (coefficient d (α 0) (α 2)))
  early : ∀ᶠ t : ℝ in 𝓝[>] 0, coefficient d (α 0) (α 2) / 2 * t^4 < electricJoules d t
  rates : ∃ m > (0:ℝ), ∃ C > (0:ℝ), ∀ s ≥ (0:ℝ), ∀ t ≥ (0:ℝ),
    coefficient d s t ∈ Icc (m*(1+s+t)^2) (C*(1+s+t)^2)
  near_vacuum : ∀ δ > (0:ℝ), ∀ e : Space, ‖e‖ = 1 →
    let D := Sensor.rim v w Λ δ
    let C := Sensor.price D e (affine d (α 0) (α 2))
    0 < C ∧ Tendsto (fun t => Sensor.joules d D e t / t^4) (𝓝[>] 0) (𝓝 C)
  simultaneous : ∀ δ > (0:ℝ), ∀ R : ℝ, α 0 ≤ R → α 2 ≤ R →
    let D := Sensor.rim v w Λ δ
    ∃ m > (0:ℝ), (∀ e : Space, ‖e‖ = 1 → ∀ s ∈ Icc (0:ℝ) R, ∀ t ∈ Icc (0:ℝ) R,
      m ≤ Sensor.price D e (affine d s t)) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ e : Space, ‖e‖ = 1 → m/2*t^4 < Sensor.joules d D e t

theorem electric_law (r : Measurement dc) (p : ∀ i, 0 ≤ α i) : ElectricLaw dc := by
  obtain ⟨a,g,h⟩ := positive_quartic r p
  exact ⟨(slope_iff dc r p).mpr rfl,affine_nonzero r p (p 0) (p 2),a,g,h,
    quadrant_bounds r p,fun _ m e n => Sensor.rim_quartic e r p m n,
    fun _ m _ k l => Sensor.simultaneous r p m k l⟩

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
