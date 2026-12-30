/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMixedStaticSlots

/-! # Transport estimate on bounded tritium exposures -/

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


variable {X : ℝ → Species.Phase → ℝ}

namespace Mixed

/-- Over bounded tritium exposure, all the remaining clocks contribute
a uniformly vanishing perturbation in the phase norm and transport norm. -/
theorem static_near (d₀ : BalancedPulse b W S w Λ L F hi rate)
    {R : ℝ} {Q : ℝ → ℝ} (q : Tendsto (fun y => Q y / y) atTop (𝓝 0))
    (T : ℝ) {η : ℝ} (p : 0 < η) :
    ∀ᶠ y : ℝ in atTop, ∀ α, Band R Q y α → ∀ t > (0:ℝ), y*t ≤ T →
      Angular.Bound (moving d₀ α t - Exposure.moving d₀ y t) η ∧
      Angular.Bound (transport d₀ (moving d₀ α t) - transport d₀ (Exposure.moving d₀ y t)) η := by
  obtain ⟨σ,r,d⟩ := Angular.static_six d₀.profile.data (magnetic_cont d₀) p
  filter_upwards [others_time (R:=R) q T r] with y h
  intro α a t pt j
  rw [a.remove d₀ t,a.remove_transport d₀ t]
  exact d _ a.others_pos t pt.le (h α a t pt j)

end Mixed

end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
