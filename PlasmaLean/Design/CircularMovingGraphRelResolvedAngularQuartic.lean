/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularComparison

/-! # The kinetic angular trace and the quartic electric-energy law -/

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


/-- The regular part of the phase derivative is collision minus
transport by the actual launch field. The orbit itself is kept intact. -/
theorem matched_phase (r : Measurement dc) (p : ∀ i, 0 ≤ α i) :
    let Y := J.state w Λ (S (w/Λ))
    let H := regularSlope dc
    MemLp H 2 Species.ν ∧ Represents r (realized r H) ∧
      PhaseExpansion x (chargeUnit ε) Y α (realized r H) H :=
  ⟨regularSlope_mem dc,realized_rep r _,
    phase_transfer r p (regularSlope_mem dc) (comparison dc p)⟩

/-- The coefficient can be zero. The conclusion is the exact normalized
limit, expressed in joules, for arbitrary nonnegative angular rates. -/
theorem matched_quartic (r : Measurement dc) (p : ∀ i, 0 ≤ α i) :
    let U := field v dc.width dc.length
    let Y := J.state w Λ (S (w/Λ))
    let H := regularSlope dc
    ∃ B : MaxwellGroup.State,
      (∀ᵐ z, Integrable (firstIntegrand x (chargeUnit ε) Y α H z) Species.μ ∧
        B z = firstMoment x (chargeUnit ε) Y α H z) ∧
      CurrentSlope dc.evolution.J (current₀ dc) B ∧
      project B = B ∧
      Tendsto (fun t : ℝ => (t^2)⁻¹ • (forced U (fun s => -dc.evolution.J s) t - U))
        (𝓝[>] 0) (𝓝 ((2:ℝ)⁻¹ • (-B))) ∧
      Tendsto (fun t : ℝ => electricJoules dc t / t^4)
        (𝓝[>] 0) (𝓝 (pressureUnit * SI.light^3 * ‖B‖^2 / 8)) :=
  response_of_comparison r p (regularSlope_mem dc) (comparison dc p)

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
