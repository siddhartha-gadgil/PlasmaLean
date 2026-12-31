/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumImage

/-! # Complete attainable bands of late-exposure energy readings -/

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


def span (d₀ : BalancedPulse b W S w Λ L F hi rate) (P : MaxwellGroup.State →L[ℝ] H) :=
  Icc (critical d₀ P) (level P (current₀ d₀))

/-- As time shrinks and the summed active exposure diverges, the entire
range of readings over splits converges to an explicit closed interval.
The time and exposure thresholds work for all measured vessel windows
at once, even those on which the limiting current is invisible. -/
theorem readings (d₀ : BalancedPulse b W S w Λ L F hi rate) (p : 0 < η) :
    ∃ U ≥ (1:ℝ), ∃ σ ∈ Ioc (0:ℝ) 1, ∀ t ∈ Ioc (0:ℝ) σ, ∀ R : ℝ, U ≤ R*t →
    ∀ s : Series d₀ R,
    Near (s.velocities t) (limitSet d₀) η ∧
    Near (Set.range fun a => perSquare (electricJoules (s.pulse a)) t) (span d₀ project) η ∧
    ∀ D : Set Space, MeasurableSet D → D ⊆ expand Λ v.W → ∀ e : Space, ‖e‖ = 1 →
      Near (Set.range fun a => perSquare (measuredJoules (s.pulse a) D e (s.measured a)) t)
        (span d₀ (Sensor.probe D e)) η := by
  obtain ⟨U,u,σ,v,w⟩ := simultaneous d₀ p
  refine ⟨U,u,σ,v,?_⟩
  intro t i R h s
  obtain ⟨x,y⟩ := w t i R h s
  have l : t ∈ Ioc (0:ℝ) 10 := ⟨i.1,i.2.trans (v.2.trans (by norm_num))⟩
  refine ⟨x,?_,?_⟩
  · rw [← s.total l,span,← limit_image (launch_visible d₀)]
    exact y electric_projection
  intro D z m e n
  rw [← s.window l z m n,span,← limit_probe d₀]
  exact y (probe_cap _ n)

end Timing

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
