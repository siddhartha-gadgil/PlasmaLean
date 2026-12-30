/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMixedResidual

/-! # Rate dependent trials and the effective angular source -/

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


namespace Mixed

variable (d₀ : BalancedPulse b W S w Λ L F hi rate)
  {X : ℝ → Species.Phase → ℝ} {y T η γ R : ℝ} {Q : ℝ → ℝ}

open Discrepancy.Comparison

/-- A trial may depend on the high rates. Its residual only requires
convergence for the actual scaled jump, and an initial error of order
η is allowed. -/
structure Plan (T η y : ℝ) (α : Fin 6 → ℝ) (X : ℝ → Species.Phase → ℝ) : Prop where
  profile : Profile X
  start : Angular.Bound (X 0) η
  jump : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ r ∈ Icc (0:ℝ) T,
    Angular.Bound (⇑(source d₀ r) - forced X r +
      (y⁻¹ • Angular.jump (clock α) δ (X r) - lap (X r))) (2*η)
  drift : ∀ d : BalancedPulse b W S w Λ L F hi (clock α), ∀ᶠ n in atTop,
    ∀ s ∈ Icc (0:ℝ) (T/y), ∀ u ∈ Icc (0:ℝ) T,
      Angular.Bound (y⁻¹ • X u) η ∧ Angular.Bound (y⁻¹ • driftAt d n s (X u)) η

structure Prepared (X : ℝ → Species.Phase → ℝ) (T η γ t y : ℝ) {α : Fin 6 → ℝ}
    (d : BalancedPulse b W S w Λ L F hi (clock α)) (n : ℕ) : Prop where
  trunc : ∀ u ∈ Icc (0:ℝ) 1, Truncated L ((d.evolution.run n).f u)
  phase : ∀ s ∈ Ioo (0:ℝ) t, ∀ u ∈ Icc (0:ℝ) T,
    Angular.Bound (y⁻¹ • X u) η ∧ Angular.Bound (y⁻¹ • driftAt d n s (X u)) η

  close : ∀ s ∈ Ioo (0:ℝ) t,
    Angular.Bound (moving d₀ α (s+γ) - Exposure.moving d₀ y (s+γ)) η
  magnetic : ∀ s ∈ Ioo (0:ℝ) t,
    Angular.Bound (driftAt d n s (moving d₀ α (s+γ)) -
      transport d₀ (Exposure.moving d₀ y (s+γ))) η
  orbit : ∀ s ∈ Ioo (0:ℝ) t, Angular.Bound
    (jump (clock α) (d.evolution.ε n) (moving d₀ α (s+γ)) - speedAt d₀ α (s+γ)) η
  jump : ∀ r ∈ Icc (0:ℝ) T,
    Angular.Bound (⇑(source d₀ r) - forced X r +
      (y⁻¹ • Angular.jump (clock α) (d.evolution.ε n) (X r) - lap (X r))) (2*η)

end Mixed


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
