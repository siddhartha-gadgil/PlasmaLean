/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumProjectedDuration
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumSharp
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveColdScale

/-! # A single comparison of warm and cold detector durations -/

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


namespace Exposure

namespace Helium

/-- The three fitted time estimates share the tolerance, constants and
launch. The upper estimate for each reading permits recalibrating the
quartic coefficient independently. -/
structure Windows (d₀ : BalancedPulse b W S w Λ L F hi rate) (r : Measurement dc)
    (γ δ : ℝ) (U : Set Space) (η a B : ℝ) : Prop where
  lower : Tritium.CommonFit d₀ r γ η (a / pairClock α)
  total : ∀ H T : ℝ, T ≤ 10 → Tritium.Fits (electricJoules dc) H η T → T ≤ B/pairClock α
  warm : ∀ D : Set Space, MeasurableSet D → Sensor.rim v w Λ γ ⊆ D → U ⊆ D →
    D ⊆ expand Λ v.W → ∀ E : Space, ‖E‖ = 1 → ∀ H T : ℝ, T ≤ 10 →
      Tritium.Fits (Sensor.measuredJoules dc D E r) H η T → T ≤ B/pairClock α
  cold : ∀ D : Set Space, MeasurableSet D → Sensor.rim v w Λ γ ⊆ D →
    D ⊆ Sensor.rim v w Λ δ → ∀ E : Space, ‖E‖ = 1 →
      let Y := Sensor.measuredJoules dc D E r
      Tritium.Fits Y (Sensor.price D E (affine d₀ (α 0) (α 2))) η (a/max 1 (α 1)) ∧
      ∀ H T : ℝ, T ≤ 10 → Tritium.Fits Y H η T → T ≤ B/max 1 (α 1)

theorem Windows.warm_fit {γ η a B : ℝ} {U : Set Space} {r : Measurement dc}
    (h : Windows d r γ δ U η a B) (m : MeasurableSet D)
    (j : Sensor.rim v w Λ γ ⊆ D) (u : U ⊆ D) (z : D ⊆ expand Λ v.W)
    (E : Space) (n : ‖E‖ = 1) :
    let Y := Sensor.measuredJoules dc D E r
    Tritium.Fits Y (Sensor.price D E (affine d (α 0) (α 2))) η (a/pairClock α) ∧
      ∀ H T : ℝ, T ≤ 10 → Tritium.Fits Y H η T → T ≤ B/pairClock α :=
  ⟨h.lower.2 D m j z E n,h.warm D m j u z E n⟩

end Helium


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
