/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumGate

/-! # Local matching with the propagated tritium stress restored -/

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
namespace Spectrum

open Velocity LaunchStress
open Rel.Transfer Rel.Kernel.Local.Reaction
open Bath (Turn)
variable {i : Fin 6} {p : Space} {f : Space → ℝ} {H : Species.Phase → ℝ}
variable {e : Space} {η : ℝ}

variable {a : Spectrum}

def shift (d₀ : BalancedPulse b W S w Λ L F hi rate) (d e : ℝ) :=
  d • scatter d₀.profile.data 0 + e • scatter d₀.profile.data 2

theorem weighted_identity {q z u a t H G c j w : ℝ}
    (p : q ≠ 0) (k : H*t = c) (m : G = H*z) :
    G*u - H*(a+w) = (c/q)*j + H/q * ((q*(z*u-a)-t*j)-q*w) := by
  subst G c
  field_simp
  ring

set_option maxHeartbeats 500000 in
theorem balance (d e : ℝ) (r : Measurement dc) (p : ∀ i, 0 ≤ α i)
    (f : a.Fixed) (w₁ : 0 ≤ s) (t : ℝ) (v₁ : Off dc η)
    {h g : ℝ → ℝ} {κ : ℝ}
    (k : ∀ t ∈ Ioc (0:ℝ) η,
      h t * Reciprocal.dragSum x d e (cold t) = κ ∧
      g t = h t * Velocity.ZB (calibrated x) (cold t))
    (E : Space)
    (o : ∀ᵐ z, fraction w (expand Λ (outsideRegion v)) z ∈ Ioc (0:ℝ) η →
      ∀ᵐ u ∂Species.μ, reaction₀ dc (z,u) = 0) :
    let Y := J.state w Λ (S (w/Λ))
    let P := stressRow (x:=x) (ε:=ε) (J:=J) (w:=w) (Λ:=Λ) (S:=S) E
    let Q := a.corrected dc s t E
    let j := fun z => (κ/chargeUnit ε) • Y.current z
    let θ := fraction w (expand Λ (outsideRegion v))
    ∀ᵐ z, θ z ∈ Ioc 0 η →
      g (θ z) * fieldDiv P z - h (θ z) * fieldDiv Q z = ⟪E,j z⟫ +
        h (θ z)/chargeUnit ε * Sensor.direction E ((a.instant dc s t + shift dc d e) z) := by
  intro Y P Q j θ
  obtain ⟨y,u⟩ := exists_current dc
  have q := (current_active dc.profile.data y u).1
  filter_upwards [Onset.projection d e r p,o,correction_eq dc f w₁ t v₁ r p E,
    Lp.coeFn_add (a.instant dc s t) (shift dc d e),
    Lp.coeFn_add (shift dc d e) (intercept dc)] with z i l m n a₁ z₁
  have u := i (l z₁) E
  change Sensor.direction E ((shift dc d e + intercept dc) z) = _ at u
  rw [a₁,Pi.add_apply,map_add,Velocity.response,← pressure_equation (d:=dc) z₁.1] at u
  have d₁ := Plane.div_sum ((stress_smooth dc E).differentiable one_ne_zero z)
    ((a.correction_smooth dc w₁ t E).differentiable one_ne_zero z)
  change fieldDiv Q z = _ at d₁
  unfold j
  rw [real_inner_smul_right,d₁,n,Pi.add_apply,map_add,m z₁.2,add_comm (_ - _),← add_sub_assoc,u]
  exact weighted_identity q (k _ z₁).1 (k _ z₁).2

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
