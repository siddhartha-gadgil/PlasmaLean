/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetRimProject

/-! # Charge-weighted cold balance in two polarizations -/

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
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

open Onset.Exposure
namespace Spectral
open Discrepancy.Comparison
variable {X Y : ℝ → Species.Phase → ℝ} {T γ δ R : ℝ}
  {Z : ℝ → PhaseHilbert} {a : Spectrum}

namespace Strip
open Velocity LaunchStress Mollifier.Residual
open Spectrum (speedSq speedSq_nonneg speed_integrable quarter_speed trace_nonneg speed_trace
  base label label_formula multiplier finite)
variable {e : Space}
def offset (d : Loaded b W S w Λ) (A B : ℝ) :=
  A • scatter d.profile.data 0 + B • scatter d.profile.data 2

theorem offset_eq (A B : ℝ) (r : Physical d L hi α K) (p : b.Q ≤ L) (f : Space) :
    let Y := J.state w Λ (S (w/Λ))
    ∀ᵐ z, (∀ᵐ u ∂Species.μ, launchReaction r (z,u) = 0) →
      Sensor.direction f (offset d A B z) =
        -(Reciprocal.dragSum x A B (Y.scale z) * ⟪f,Y.current z⟫) := by
  intro Y
  filter_upwards [Release.projection A B r p,launch_force r p,
    Lp.coeFn_add (offset d A B) (baseline r)] with z i j k m
  have q := i m f
  change Sensor.direction f ((offset d A B + baseline r) z) = _ at q
  have t := j m f
  change Sensor.direction f (baseline r z) = _ at t
  rw [k,Pi.add_apply,map_add,t] at q
  unfold Y
  linear_combination q

set_option maxHeartbeats 500000 in
theorem balance (A B : ℝ) (r : Physical d L hi α K) (p : b.Q ≤ L)
    (k₀ : a.Fixed) (w₁ : 0 ≤ s) (t : ℝ) (v₁ : Inactive r η)
    {h g : ℝ → ℝ} {κ : ℝ}
    (k : ∀ t ∈ Ioc (0:ℝ) η,
      h t * Reciprocal.dragSum x A B (cold t) = κ ∧
      g t = h t * Velocity.ZB (calibrated x) (cold t))
    (e f : Space) (n₀ : ‖e‖ = 1)
    (o : ∀ᵐ z, fraction w (expand Λ (outsideRegion v)) z ∈ Ioc (0:ℝ) η →
      ∀ᵐ u ∂Species.μ, launchReaction r (z,u) = 0) :
    let Y := J.state w Λ (S (w/Λ))
    let P := stressRow (x:=x) (ε:=ε) (J:=J) (w:=w) (Λ:=Λ) (S:=S) e
    let Q := corrected a d s t e
    let j := fun z => (κ/chargeUnit ε) • Y.current z
    let θ := fraction w (expand Λ (outsideRegion v))
    ∀ᵐ z, θ z ∈ Ioc 0 η →
      g (θ z) * fieldDiv P z - h (θ z) * fieldDiv Q z = ⟪f,j z⟫ +
        h (θ z)/chargeUnit ε * Sensor.direction e ((instant a r s t + lift e f (offset d A B)) z) := by
  intro Y P Q j θ
  obtain ⟨y,u⟩ := exists_current d
  have q := (current_active d.profile.data y u).1
  filter_upwards [launch_force r p,o,correction_eq r p k₀ w₁ t v₁ e,
    Lp.coeFn_add (instant a r s t) (lift e f (offset d A B)),
    lift_ae e f n₀ (offset d A B),offset_eq A B r p f] with z i l m n a₁ o₁ z₁
  have u := i (l z₁) e
  change Sensor.direction e (baseline r z) = _ at u
  rw [Velocity.response,← pressure_equation (d:=d) z₁.1] at u
  have d₁ := Plane.div_sum ((Release.stress_smooth (d:=d) e).differentiable one_ne_zero z)
    ((correction_smooth a d w₁ t e).differentiable one_ne_zero z)
  change fieldDiv Q z = _ at d₁
  unfold j
  rw [real_inner_smul_right,d₁,n,Pi.add_apply,map_add,m z₁.2,a₁,o₁ (l z₁),u,
    ← sub_eq_add_neg,sub_right_comm]
  exact Spectrum.weighted_identity q (k _ z₁).1 (k _ z₁).2

end Strip
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
