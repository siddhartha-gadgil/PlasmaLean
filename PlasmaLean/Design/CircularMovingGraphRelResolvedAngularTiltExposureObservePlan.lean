/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserve

/-! # Comparison data for a release frozen on the observation scale -/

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


namespace Observe

variable (d₀ : BalancedPulse b W S w Λ L F hi rate)
  {a : Rates} {X Y : ℝ → Species.Phase → ℝ} {T η γ R : ℝ}
  {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ}

open Discrepancy.Comparison

/-- A trial may depend on the high rates. Its residual only requires
convergence for the actual scaled jump, and an initial error of order
η is allowed. -/
structure Plan (T η y : ℝ) (α : Fin 6 → ℝ) (X : ℝ → Species.Phase → ℝ) : Prop where
  profile : Profile X
  start : Angular.Bound (X 0) η
  jump : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ r ∈ Icc (0:ℝ) T,
    Angular.Bound (⇑(source d₀ 0) - forced X r +
      (y⁻¹ • Angular.jump (Mixed.clock α) δ (X r) - lap (X r))) (2*η)
  drift : ∀ d : BalancedPulse b W S w Λ L F hi (Mixed.clock α), ∀ᶠ n in atTop,
    ∀ s ∈ Icc (0:ℝ) (T/y), ∀ u ∈ Icc (0:ℝ) T,
      Angular.Bound (y⁻¹ • X u) η ∧ Angular.Bound (y⁻¹ • driftAt d n s (X u)) η

structure Prepared (X : ℝ → Species.Phase → ℝ) (T η γ t y : ℝ) {α : Fin 6 → ℝ}
    (d : BalancedPulse b W S w Λ L F hi (Mixed.clock α)) (n : ℕ) : Prop where
  trunc : ∀ u ∈ Icc (0:ℝ) 1, Truncated L ((d.evolution.run n).f u)
  phase : ∀ s ∈ Ioo (0:ℝ) t, ∀ u ∈ Icc (0:ℝ) T,
    Angular.Bound (y⁻¹ • X u) η ∧ Angular.Bound (y⁻¹ • driftAt d n s (X u)) η

  close : ∀ s ∈ Ioo (0:ℝ) t,
    Angular.Bound (Mixed.moving d₀ α (s+γ) - orbit d₀ 0) η
  magnetic : ∀ s ∈ Ioo (0:ℝ) t,
    Angular.Bound (driftAt d n s (Mixed.moving d₀ α (s+γ)) -
      transport d₀ (orbit d₀ 0)) η
  mismatch : ∀ s ∈ Ioo (0:ℝ) t, Angular.Bound
    (jump (Mixed.clock α) (d.evolution.ε n) (Mixed.moving d₀ α (s+γ)) - Mixed.speedAt d₀ α (s+γ)) η
  jump : ∀ r ∈ Icc (0:ℝ) T,
    Angular.Bound (⇑(source d₀ 0) - forced X r +
      (y⁻¹ • Angular.jump (Mixed.clock α) (d.evolution.ε n) (X r) - lap (X r))) (2*η)

end Observe


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
