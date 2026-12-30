/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveColdUniform
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveColdUpper

/-! # Two-sided cold-detector time scales for arbitrary product rates -/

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

/-- A sharp interval scale on cold detectors. The lower estimate uses
the actual launch coefficient. The upper estimate permits any fitted
coefficient and its constant is uniform as the tolerance decreases. -/
theorem cold_duration_uniform {R γ : ℝ} (r₀ : Measurement dc) (p₀ : ∀ i, 0 ≤ α i)
    (o : Exposure.Off dc δ) (q : 0 < γ) (u : 0 ≤ R) :
    ∃ C > (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), η ∈ Ioo (0:ℝ) 1 ∧
    ∃ a ∈ Ioc (0:ℝ) 1,
    ∀ ξ : Fin 6 → ℝ, (∀ i, 0 ≤ ξ i) → ξ 0 ≤ R → ξ 2 ≤ R →
    ∀ y : BalancedPulse b W S w Λ L F hi (fun i z => ξ i/z^3), ∀ r : Measurement y,
    ∀ D : Set Space, MeasurableSet D → rim v w Λ γ ⊆ D → D ⊆ rim v w Λ δ →
    ∀ e : Space, ‖e‖ = 1 →
      let Y := measuredJoules y D e r
      Tritium.Fits Y (price D e (affine dc (ξ 0) (ξ 2))) η (a/max 1 (ξ 1)) ∧
      ∀ H T : ℝ, T ≤ 10 → Tritium.Fits Y H η T → T ≤ C/max 1 (ξ 1) := by
  obtain ⟨C,c,g⟩ := Exposure.Rates.uniform_duration dc q R
  refine ⟨C,c,?_⟩
  filter_upwards [g] with η h
  obtain ⟨a,l,_,_,f⟩ := bounded_cold r₀ p₀ o q u h.1

  refine ⟨h.1,a,l,?_⟩
  intro ξ p b₀ b₂ y r D j k m e n Y
  constructor
  · have lo := (f ξ p b₀ b₂ y r D j k m e n).early
    rw [div_one] at lo
    exact lo
  intro H T t
  exact (h.2 ξ p b₀ b₂ y r H T t).2 _ j k (m.trans (rim_inside dc δ)) e n

end Sensor

end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
