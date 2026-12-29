/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetCoefficient

/-! # From phase asymptotics to current, fields and energy on the same pulse -/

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
  {r : Measurement dc} {f : ℝ → Species.Phase → ℝ} {H : Species.Phase → ℝ}

/-- All the coefficients use the same velocity integral. The kinetic
hypothesis keeps the singular angular semigroup intact, so it does
not ask for a strong derivative of the entire phase density. -/
theorem response (p : ∀ i, 0 ≤ α i) (m : Represents r f) (j : MemLp H 2 Species.ν)
    (e : PhaseExpansion x (chargeUnit ε) (J.state w Λ (S (w/Λ))) α f H) :
    let U := field v dc.width dc.length
    let Y := J.state w Λ (S (w/Λ))
    ∃ B : MaxwellGroup.State,
      (∀ᵐ z, Integrable (firstIntegrand x (chargeUnit ε) Y α H z) Species.μ ∧
        B z = firstMoment x (chargeUnit ε) Y α H z) ∧
      CurrentSlope dc.evolution.J (current₀ dc) B ∧
      project B = B ∧
      Tendsto (fun t : ℝ => (t^2)⁻¹ • (forced U (fun s => -dc.evolution.J s) t - U))
        (𝓝[>] 0) (𝓝 ((2:ℝ)⁻¹ • (-B))) ∧
      Tendsto (fun t : ℝ => electricJoules dc t / t^4)
        (𝓝[>] 0) (𝓝 (pressureUnit * SI.light^3 * ‖B‖^2 / 8)) := by
  obtain ⟨B,y,z⟩ := current_derivative p m j e
  refine ⟨B,?_,z,slope_electric dc z,quadratic dc z,quartic dc z⟩
  filter_upwards [y,full_integral dc.profile.data p j (inherited m e)] with a u h
  exact ⟨h.1,u.trans h.2⟩

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
