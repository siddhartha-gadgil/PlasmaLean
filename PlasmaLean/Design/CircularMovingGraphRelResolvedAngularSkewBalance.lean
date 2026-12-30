/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularSkewProjection
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetPlaneSkew

/-! # The cold balance at an infinite-rate limit with a nontrivial angular defect -/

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

open LaunchStress

variable (d : BalancedPulse b W S w Λ L F hi rate)


namespace Sensor

variable (D : Set Space) (e : Space)


open Onset.Skew

variable {σ : ℝ}


variable {η κ : ℝ} {h g : ℝ → ℝ}



theorem skew_balance (r : Measurement dc) (p : ∀ i, 0 ≤ α i)
    (k : ∀ t ∈ Ioc (0:ℝ) η,
      h t * Reciprocal.dragSum x σ (1-σ) (cold t) = κ ∧
      g t = h t * Velocity.ZB (calibrated x) (cold t))
    (f : Space)
    (o : ∀ᵐ z, fraction w (expand Λ (outsideRegion v)) z ∈ Ioc (0:ℝ) η →
      ∀ᵐ u ∂Species.μ, reaction₀ dc (z,u) = 0)

    (l : η ≤ δ)
    (n : pair dc (rim v w Λ δ) e = 0)
    (a : stationary dc (rim v w Λ δ) e +
      Onset.Skew.blend σ (pair dc (rim v w Λ δ) f) = 0) :
    let Y := J.state w Λ (S (w/Λ))
    let P := stressRow (x:=x) (ε:=ε) (J:=J) (w:=w) (Λ:=Λ) (S:=S) e
    let Q := Velocity.stress (calibrated x) Y e
    let j := fun z => (κ/chargeUnit ε) • Y.current z
    let θ := fraction w (expand Λ (outsideRegion v))
    ∀ᵐ z, θ z ∈ Ioc 0 η →
      ⟪e,j z⟫ = 0 ∧ g (θ z) * fieldDiv P z - h (θ z) * fieldDiv Q z = ⟪f,j z⟫ := by
  intro Y P Q j θ
  obtain ⟨y,u⟩ := exists_current dc
  have q := (current_active dc.profile.data y u).1
  have c := mixed_kernel dc (rim v w Λ δ) e (σ:=0) ⟨le_rfl,zero_le_one⟩
    (by simp [n,Onset.Skew.blend])
  have t := (ae_restrict_iff' (measurable_rim (d:=dc) δ)).mp c
  have h₁ := (ae_restrict_iff' (measurable_rim (d:=dc) δ)).mp
    (skew_projection (rim v w Λ δ) e f r p a)
  filter_upwards [t,h₁,o] with z i j₀ b m
  have k₀ : z ∈ rim v w Λ δ := ⟨m.1,m.2.trans l⟩
  have o₀ := j₀ k₀ (b m)
  rw [Velocity.response,← pressure_equation (d:=dc) m.1] at o₀
  unfold j
  rw [real_inner_smul_right,real_inner_smul_right]
  exact ⟨by rw [show ⟪e,Y.current z⟫ = 0 from i k₀,mul_zero],scalar_balance q o₀ (k _ m).1 (k _ m).2⟩

end Sensor

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
