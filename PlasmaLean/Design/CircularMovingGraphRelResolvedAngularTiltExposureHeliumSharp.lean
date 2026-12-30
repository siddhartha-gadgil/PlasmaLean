/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumLower
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumDuration

/-! # Sharp tritium and fast helium time scale of the total energy -/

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

open Rel.Transfer Rel.Kernel.Local.Reaction

/-- A common fit works up to the reciprocal of the faster of tritium
and newborn helium. Even allowing a new coefficient in each experiment,
the total energy cannot fit significantly longer. -/
theorem sharp {m : ℝ → ℝ} {C : ℝ} (h : Sensor.Polarized d m C)
    (r₀ : Measurement d) (p : 0 < ε) (j : Overlap d r₀) (q : 0 < δ) (R : ℝ) :
    ∃ B > (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), η ∈ Ioo (0:ℝ) 1 ∧
    ∃ a ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → α 0 ≤ R → α 2 ≤ R →
    ∀ d' : BalancedPulse b W S w Λ L F hi (Mixed.clock α), ∀ r : Measurement d',
      Tritium.CommonFit d r δ η (a / pairClock α) ∧
      ∀ H T : ℝ, T ≤ 10 → Tritium.Fits (electricJoules d') H η T → T ≤ B/pairClock α := by
  obtain ⟨B,i,g⟩ := duration d r₀ p j R
  refine ⟨B,i,?_⟩
  filter_upwards [g] with η f
  obtain ⟨a,u,k⟩ := lower h q f.1 R
  exact ⟨f.1,a,u,fun α n l r d' w => ⟨k α n l r d' w,f.2 α n l r d' w⟩⟩

end Helium

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
