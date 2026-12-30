/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularSkewPrice

/-! # All-rate directional electric response on the actual finite pulse -/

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



/-- The lower bound for the leading directional coefficient is uniform
over the entire nonnegative rate quadrant and the whole sphere of
polarizations. The near-launch time interval is common to all unit
directions for the measured trajectory. It can depend on the trajectory
and the chosen positive outer fraction threshold. -/
structure UniformElectricLaw (d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)) : Prop
    extends ElectricLaw d where
  all_rates : ∀ δ > (0:ℝ),
    let D := Sensor.rim v w Λ δ
    ∃ m > (0:ℝ), (∀ e : Space, ‖e‖ = 1 → ∀ s ≥ (0:ℝ), ∀ t ≥ (0:ℝ),
      m ≤ Sensor.price D e (affine d s t)) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ e : Space, ‖e‖ = 1 → m/2*t^4 < Sensor.joules d D e t
  all_directions : ∀ δ > (0:ℝ), ∀ a > (0:ℝ),
    let D := Sensor.rim v w Λ δ
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ e : Space, ‖e‖ = 1 →
      |Sensor.joules d D e t / t^4 - Sensor.price D e (affine d (α 0) (α 2))| < a

theorem uniform_electric_law (r : Measurement dc) (p : ∀ i, 0 ≤ α i) :
    UniformElectricLaw dc :=
  ⟨electric_law r p,fun _ h => Sensor.all_rates r p h,
    fun _ _ _ h => Sensor.uniform_quartic dc _ ((slope_iff dc r p).mpr rfl) h⟩

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
