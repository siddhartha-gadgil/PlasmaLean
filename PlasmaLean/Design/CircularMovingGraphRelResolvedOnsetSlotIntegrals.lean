/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetPairing

/-! # The six restricted averages recover every tested velocity integral -/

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
open Rel.Kernel.Local.Reaction
open Average (Spacetime)
open Angular

variable {A₁ : ℝ} {u₁ u₂ u₃ : Species.Phase → ℝ} {u₄ : ℕ → Species.Phase → ℝ}
open Pulse.Discrepancy.Rays
open Rel.Kernel.Local
variable {g₀ : SpaceSlots} {v₀ : Species.Momentum → ℝ} {u₀ : Spacetime}
  {φ₀ : Species.Momentum → ℝ}

theorem slot_integrals (i : Integrable (fun p => v₀ p * φ₀ p) Species.μ)
    (e : ∀ j, ∀ᵐ p, v₀ (j,p) = cropped L g₀ j u₀ p) :
    (∫ p, v₀ p * φ₀ p ∂Species.μ) =
      ∑ j, Kernel.Local.average (Average.ν L) (fun p => φ₀ (j,p)) (g₀ j) u₀ := by
  rw [Species.μ,integral_prod _ i,integral_count]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Kernel.Local.average,Average.ν,← integral_indicator measurableSet_closedBall]
  apply integral_congr_ae
  filter_upwards [e j] with y h
  rw [h,cropped]
  by_cases b : y ∈ closedBall (0:Space) L
  · rw [indicator_of_mem b,indicator_of_mem b,mul_comm]
  rw [indicator_of_notMem b,indicator_of_notMem b,zero_mul]

theorem slot_limit {G : Fin 6 → ℕ → Spacetime → Space → ℝ}
    {vₙ : ℕ → Species.Momentum → ℝ}
    (c : Continuous φ₀) (i : Integrable (fun p => v₀ p * φ₀ p) Species.μ)
    (e : ∀ j, ∀ᵐ p, v₀ (j,p) = cropped L g₀ j u₀ p)
    (b : ∀ᶠ n in atTop, Integrable (fun p => vₙ n p * φ₀ p) Species.μ ∧
      ∀ j, ∀ᵐ p, vₙ n (j,p) = cropped L (fun k => G k n) j u₀ p)
    (l : TestsAt L G g₀ u₀) :
    Tendsto (fun n => ∫ p, vₙ n p * φ₀ p ∂Species.μ)
      atTop (𝓝 (∫ p, v₀ p * φ₀ p ∂Species.μ)) := by
  rw [slot_integrals i e]
  have r := tendsto_finsetSum Finset.univ (fun j _ =>
    l j (fun p => φ₀ (j,p)) (c.comp (continuous_const.prodMk continuous_id)))
  refine r.congr' ?_
  filter_upwards [b] with n v
  exact (slot_integrals v.1 v.2).symm

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
