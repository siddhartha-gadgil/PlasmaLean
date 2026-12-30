/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveElectric

/-! # All product regimes on clocks faster than tritium -/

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


theorem resting_subsequence (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (R : ℝ) (y : ℕ → ℝ) (α : ℕ → Fin 6 → ℝ) (py : ∀ n, 0 < y n)
    (p : ∀ n i, 0 ≤ α n i) (l : ∀ n, α n 0 ≤ R) (r : ∀ n, α n 2 ≤ R)
    (t : Tendsto y atTop atTop) (h : Tendsto (fun n => α n 1 / y n) atTop (𝓝 0)) :
    ∃ a : Rates, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      a.Path R (fun n i => if i = 1 then y (φ n) else α (φ n) i) ∧
      ∀ s > (0:ℝ), ∀ η > (0:ℝ), ∀ᶠ n in atTop,
      ∀ d : BalancedPulse b W S w Λ L F hi (Mixed.clock (α (φ n))), Measurement d →
        ‖normalizedElectric d (s/y (φ n)) -
          (response (a.restSlow (chargeUnit ε) L) (a.restFast (chargeUnit ε) L)
            (fun _ => source d₀ 0) s + pulseSlope d₀.profile.data (α (φ n)) 0)‖ ≤ η := by
  obtain ⟨a,φ,k,j⟩ := Observe.extract R y α py p l r t h
  exact ⟨a,φ,k,j.ratios,fun _ e _ u => j.electric d₀ e u⟩


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
