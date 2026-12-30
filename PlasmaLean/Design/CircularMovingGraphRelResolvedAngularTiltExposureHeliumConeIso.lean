/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumConeTensor

/-! # Near-isotropy of the tritium profile with a uniform relative stress tolerance -/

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
open LaunchStress
open Bath (Direction)
open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open Rel.Collision (Incident)
variable {i : Incident} {p q j : Space} {o : Direction} {a : ℝ}
variable {f : ℝ → ℝ}

def Tolerance {a : Preparation} (x : Zone a c 1) (κ δ : ℝ) : Prop :=
  ∀ (l : ℝ), l ∈ Ioc (0:ℝ) 1 → ∀ (P : ℝ) (σ : Space →ₗ[ℝ] Space),
    (∀ X : Space, |⟪σ X,X⟫| ≤ δ * P * ‖X‖^2) → ∀ (q : ℝ) (j : Space),
    ∀ p u : Space, ‖p‖ = ‖u‖ →
      let f := ((calibrated x).profile q l P j σ).T
      |f p - f u| ≤ κ/24 * f u

theorem tolerance {a : Preparation} (x : Zone a c 1) (κ : ℝ) (k : κ ∈ Ioc (0:ℝ) 1) :
    ∃ δ > (0:ℝ), Tolerance x κ δ := by
  let Y := calibrated x
  obtain ⟨R,b⟩ := (isBounded_iff_subset_closedBall 0).mp Y.T.packet.k.isBounded
  obtain ⟨M,hM,v⟩ := Y.ratios zero_lt_one R
  let δ := min (1/2) ((κ/24)/M)
  have o := k.1
  have a : 0 < δ := by unfold δ; positivity
  refine ⟨δ,a,?_⟩
  intro l hl P σ stress q j p u r
  have b₀ : 0 ≤ P := by
    have e := (abs_nonneg _).trans (stress (Layer.axis 0))
    rw [Layer.unit_axis,one_pow,mul_one] at e
    exact nonneg_of_mul_nonneg_right e a
  let g := Y.moments l
  have sm : 16*g.total*R^2*δ ≤ κ/24*g.Q := by
    have a₀ : δ*M ≤ κ/24 := (le_div_iff₀ hM).mp (min_le_right _ _)
    have b := (v l ⟨hl.1.le,hl.2⟩).1
    exact (mul_le_mul_of_nonneg_right b a.le).trans
      (by linarith only [mul_le_mul_of_nonneg_right a₀ g.quad.le])
  let f := Y.T.packet.f
  let d := shape (Y.number l P σ) 0 (g.adjust weights l) (axes σ)
  change |(1/2:ℝ)/l^3*f (l⁻¹ • p)*d (l⁻¹ • p) - (1/2:ℝ)/l^3*f (l⁻¹ • u)*d (l⁻¹ • u)| ≤
    κ/24*((1/2:ℝ)/l^3*f (l⁻¹ • u)*d (l⁻¹ • u))
  have u₀ : ‖l⁻¹ • p‖ = ‖l⁻¹ • u‖ := by rw [norm_smul,norm_smul,r]
  have e : f (l⁻¹ • p) = f (l⁻¹ • u) := tritium x _ _ u₀
  rw [e]
  by_cases w : f (l⁻¹ • u) = 0
  · simp [w]
  have ss : ‖l⁻¹ • u‖ ≤ R := mem_closedBall_zero_iff.mp (b (subset_tsupport _ w))
  have g₀ := anisotropy_bound g hl.1 b₀ k (min_le_left _ _) sm stress
  have n : |d (l⁻¹ • p) - d (l⁻¹ • u)| ≤ κ/24*d (l⁻¹ • u) := by
    simp only [d,shape,inner_zero_left,add_zero,Mixture.number]
    exact perturbation_pair k (g₀ _ (u₀.trans_le ss)) (g₀ _ ss)
  have p₀ : 0 ≤ (1/2:ℝ)/l^3*f (l⁻¹ • u) :=
    mul_nonneg (by have := hl.1; positivity) (Y.T.packet.p _)
  rw [← mul_sub,abs_mul,abs_of_nonneg p₀,mul_left_comm (κ/24)]
  exact mul_le_mul_of_nonneg_left n p₀

end Helium
end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
