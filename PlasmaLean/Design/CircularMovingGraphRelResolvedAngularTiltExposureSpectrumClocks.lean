/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumObservation

/-! # Simultaneous timing estimates for arbitrary nonnegative rates -/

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

/-- A common detector time interval for all six rates. For each component
or total energy channel, `Envelope.absolute` gives the first and last
times at a small energy level. `Envelope.activation` does the same for
energy divided by squared time, with times of order `1/clockRate α`.
`Envelope.inverse` estimates the clipped rate from a single reading. -/
def Clocks (_d₀ : BalancedPulse b W S w Λ L F hi rate) : Prop :=
  ∀ δ > (0:ℝ), ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ σ ∈ Ioc (0:ℝ) 1,
  ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
  ∀ d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3), ∀ m : Measurement d,
    Envelope (electricJoules d) (clockRate α) c C σ ∧
    ∀ D : Set Space, MeasurableSet D → rim v w Λ δ ⊆ D → D ⊆ expand Λ v.W →
    ∀ e : Space, ‖e‖ = 1 →
      Envelope (measuredJoules d D e m) (clockRate α) c C σ

theorem clocks {d₀ : BalancedPulse b W S w Λ L F hi rate} (k : Law d₀) :
    Clocks d₀ := by
  intro δ p
  obtain ⟨c,i,C,j,g⟩ := k δ p
  obtain ⟨σ,l,o⟩ := g 1 zero_lt_one
  refine ⟨c/4,by positivity,C,j,σ,l,?_⟩
  intro α a d r
  obtain ⟨f,t⟩ := o α a d r
  exact ⟨observe a i j l (total_readout d₀ r a) f,
    fun D b h m e n => observe a i j l (window_readout d₀ r b m n) (t D b h m e n)⟩

end Timing

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
