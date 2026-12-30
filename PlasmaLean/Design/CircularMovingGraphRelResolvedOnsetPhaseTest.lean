/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetSlotIntegrals

/-! # Passing velocity-tested convergence to the entire phase space -/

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

def pairAt (φ u : Species.Phase → ℝ) (z : Space) :=
  ∫ p, u (z,p) * φ (z,p) ∂Species.μ

theorem phase_test (m : MemLp u₁ 2 Species.ν)
    (l : ∀ᶠ n in atTop, MemLp (u₄ n) 2 Species.ν ∧ ∀ᵐ y ∂Species.ν, ‖u₄ n y‖ ≤ A₁)
    (v : ∀ φ : Species.Phase → ℝ, Continuous φ → HasCompactSupport φ →
      ∀ᵐ z, Tendsto (fun n => pairAt φ (u₄ n) z) atTop (𝓝 (pairAt φ u₁ z))) :
    tested u₄ u₁ := by
  intro φ c k
  have a : MemLp φ 2 Species.ν := c.memLp_of_hasCompactSupport k
  have b : Integrable (fun y => u₁ y * φ y) Species.ν := m.integrable_mul a
  have g : Integrable (fun y => A₁ * ‖φ y‖) Species.ν :=
    (c.integrable_of_hasCompactSupport k).norm.const_mul A₁
  have h : ∀ᶠ n in atTop, Integrable (fun y => u₄ n y * φ y) Species.ν :=
    l.mono fun _ d => d.1.integrable_mul a
  rw [Species.ν,integral_prod _ b]
  have j : Tendsto (fun n => ∫ z, pairAt φ (u₄ n) z) atTop (𝓝 (∫ z, pairAt φ u₁ z)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun z => ∫ p, A₁ * ‖φ (z,p)‖ ∂Species.μ)
    · exact h.mono fun _ d => d.integral_prod_left.aestronglyMeasurable
    · filter_upwards [l] with n d
      filter_upwards [g.prod_right_ae,Measure.ae_ae_of_ae_prod d.2] with z i u
      apply norm_integral_le_of_norm_le i
      filter_upwards [u] with p e
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right e (norm_nonneg _)
    · exact g.integral_prod_left
    exact v φ c k
  apply j.congr'
  filter_upwards [h] with n b
  exact (integral_prod _ b).symm

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
