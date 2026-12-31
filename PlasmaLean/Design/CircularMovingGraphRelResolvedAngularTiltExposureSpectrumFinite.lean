/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumFiniteBand

/-! # The complete normalized interval at any finite exposure -/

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
namespace Spectrum

namespace Timing
open Onset.Relaxation Sensor
variable {α : Fin 6 → ℝ} {Y : ℝ → ℝ} {a c C r R σ η U E : ℝ}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : MaxwellGroup.State →L[ℝ] H} {G : ℝ}
  {d₀ : BalancedPulse b W S w Λ L F hi rate}
variable {j g : ℝ} {m : ℝ → ℝ}


/-- For positive finite exposure divide energy by
`t^2 * (min 1 (R*t))^2`. The same theorem at zero exposure retains
the full tangent information after division by `R^2*t^4`. -/
theorem finite_readings (d₀ : BalancedPulse b W S w Λ L F hi rate) (q : 0 ≤ U) (p : 0 < η) :
    ∃ N ≥ (1:ℝ), ∃ σ ∈ Ioc (0:ℝ) 1, ∃ δ > (0:ℝ),
    ∀ t ∈ Ioc (0:ℝ) σ, ∀ R ≥ N, |R*t-U| ≤ δ →
    ∀ s : Series d₀ R,
    Near (Set.range (s.scaled t)) (finiteSet d₀ U) η ∧
    Near (Set.range fun a => normalized (electricJoules (s.pulse a)) R t)
      (finiteImage d₀ project U) η ∧
    ∀ D : Set Space, MeasurableSet D → D ⊆ expand Λ v.W → ∀ e : Space, ‖e‖ = 1 →
      Near (Set.range fun a => normalized (measuredJoules (s.pulse a) D e (s.measured a)) R t)
        (finiteImage d₀ (Sensor.probe D e) U) η := by
  obtain ⟨N,u,σ,v,δ,j,w⟩ := finite_image q p d₀
  refine ⟨N,u,σ,v,δ,j,?_⟩
  intro t i R h f s
  obtain ⟨x,y⟩ := w t i R h f s
  have l : t ∈ Ioc (0:ℝ) 10 := ⟨i.1,i.2.trans (v.2.trans (by norm_num))⟩
  have a := zero_lt_one.trans_le (u.trans h)
  refine ⟨x,?_,?_⟩
  · have z := y electric_projection
    rw [← range_comp,show level project ∘ s.scaled t =
      fun i => normalized (electricJoules (s.pulse i)) R t from funext
      fun i => s.normalized_eq i a (total_readout d₀ (s.measured i) (s.positive i)) l] at z
    exact z
  intro D z m e n
  have k := y (probe_cap D n)
  rw [← range_comp,show level (Sensor.probe D e) ∘ s.scaled t =
    fun i => normalized (measuredJoules (s.pulse i) D e (s.measured i)) R t from funext
    fun i => s.normalized_eq i a (window_readout d₀ (s.measured i) z m n) l] at k
  exact k

end Timing

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
