/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveColdDuration

/-! # Two-sided interval scale on a rim chosen before all launches -/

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


namespace Sensor

theorem cold_duration {R γ : ℝ} (r₀ : Measurement dc) (p₀ : ∀ i, 0 ≤ α i)
    (o : Exposure.Off dc δ) (q : 0 < γ) (u : 0 ≤ R) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), η ∈ Ioo (0:ℝ) 1 ∧
    ∃ a ∈ Ioc (0:ℝ) 1, ∃ C > (0:ℝ),
    ∀ ξ : Fin 6 → ℝ, (∀ i, 0 ≤ ξ i) → ξ 0 ≤ R → ξ 2 ≤ R →
    ∀ y : BalancedPulse b W S w Λ L F hi (fun i z => ξ i/z^3), ∀ r : Measurement y,
    ∀ D : Set Space, MeasurableSet D → rim v w Λ γ ⊆ D → D ⊆ rim v w Λ δ →
    ∀ e : Space, ‖e‖ = 1 →
      let Y := measuredJoules y D e r
      Tritium.Fits Y (price D e (affine dc (ξ 0) (ξ 2))) η (a/max 1 (ξ 1)) ∧
      ∀ H T : ℝ, T ≤ 10 → Tritium.Fits Y H η T → T ≤ C/max 1 (ξ 1) := by
  obtain ⟨C,c,g⟩ := cold_duration_uniform r₀ p₀ o q u
  filter_upwards [g] with η h
  obtain ⟨a,l,f⟩ := h.2
  exact ⟨h.1,a,l,C,c,f⟩

theorem cold_scale (b : Family J x (chargeUnit ε) M 10) :
    ∃ δ > (0:ℝ), ∀ {W : Set Space} {w Λ L F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
      {S : ℝ → Ray.MatrixField} {α : Fin 6 → ℝ}
      {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)},
    Measurement dc → (∀ i, 0 ≤ α i) →
    ∀ γ ∈ Ioc (0:ℝ) δ, ∀ R ≥ (0:ℝ),
    ∃ C > (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), η ∈ Ioo (0:ℝ) 1 ∧
    ∃ a ∈ Ioc (0:ℝ) 1,
    ∀ ξ : Fin 6 → ℝ, (∀ i, 0 ≤ ξ i) → ξ 0 ≤ R → ξ 2 ≤ R →
    ∀ y : BalancedPulse b W S w Λ L F hi (fun i z => ξ i/z^3), ∀ r : Measurement y,
    ∀ D : Set Space, MeasurableSet D → rim v w Λ γ ⊆ D → D ⊆ rim v w Λ δ →
    ∀ e : Space, ‖e‖ = 1 →
      let Y := measuredJoules y D e r
      Tritium.Fits Y (price D e (affine dc (ξ 0) (ξ 2))) η (a/max 1 (ξ 1)) ∧
      ∀ H T : ℝ, T ≤ 10 → Tritium.Fits Y H η T → T ≤ C/max 1 (ξ 1) := by
  obtain ⟨δ,p,k⟩ := Exposure.cold_all b
  refine ⟨δ,p,?_⟩
  intro W w Λ L F hi S α d r q γ u R h
  exact cold_duration_uniform r q (k d) u.1 h

end Sensor

end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
