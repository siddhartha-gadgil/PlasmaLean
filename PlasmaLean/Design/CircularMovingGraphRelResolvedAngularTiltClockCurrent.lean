/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltClockPhase
public import PlasmaLean.Design.CircularMovingGraphRelResolvedBoundaryLayerCurrent

/-! # A rate-uniform estimate for the regular current -/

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


theorem intercept_actual (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (p : ∀ i, 0 ≤ α i) (r : Measurement dc) :
    toCurrent (chargeUnit ε) L (regularSlope dc) = intercept d₀ := by
  have m := regularSlope_mem dc
  rw [toCurrent,dite_eq_left m]
  exact Lp.ext ((currentPart_bound _ _ m).1.coeFn_toLp.trans (intercept_ae d₀ r p).symm)

theorem current_six (d₀ : BalancedPulse b W S w Λ L F hi rate) {η : ℝ} (q : 0 < η) :
    ∃ σ ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3), Measurement d →
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10), Angular.six α * t ≤ σ →
      ‖t⁻¹ • (d.evolution.J t - current₀ d) -
        (pulseSlope d₀.profile.data α t + intercept d₀)‖ ≤ η := by
  let C := Real.sqrt (flowCost (charges (chargeUnit ε)) L)
  have h : 0 ≤ C := Real.sqrt_nonneg _
  have z : 0 < C+1 := by positivity
  obtain ⟨σ,j,a⟩ := phase_six d₀ (div_pos q z)
  refine ⟨σ,j,?_⟩
  intro α hp d r
  have k := measured_split hp (realized_rep r (regularSlope d₀)) (regularSlope_mem d)
    (U:=pulseSlope d₀.profile.data α) (fun _ z => pulseSlope_ae d₀.profile.data hp z)
  filter_upwards [k,ae_restrict_mem measurableSet_Ioc] with t u ht i
  have n := a α hp d r t ht.1 i
  rw [u,intercept_actual d₀ hp r,← add_assoc,add_sub_cancel_left]
  refine (current_cost _ _ n).trans ?_
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (div_pos q z).le).trans_eq (div_mul_cancel₀ _ z.ne')

end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
