/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetPressure
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetStress
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetGate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetProjection

/-! # Every polarization is excited on every arbitrarily thin outer strip -/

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

open LaunchStress Mollifier.Residual

variable {κ δ : ℝ} {h g : ℝ → ℝ}

/-- The assumption of no projected electric response is only needed at
small positive fractions. No pointwise evaluation of a singular weight
at the vacuum is required. -/
theorem plane_balance (σD σE : ℝ) (r : Physical d L hi α K) (p : b.Q ≤ L)
    (k : ∀ t ∈ Ioc (0:ℝ) η,
      h t * Reciprocal.dragSum x (σD) (σE) (cold t) = κ ∧
      g t = h t * Velocity.ZB (calibrated x) (cold t))
    (e : Space)
    (o : ∀ᵐ z, fraction w (expand Λ (outsideRegion v)) z ∈ Ioc (0:ℝ) η →
      ∀ᵐ u ∂Species.μ, launchReaction r (z,u) = 0)
    (a : ∀ᵐ z, fraction w (expand Λ (outsideRegion v)) z ∈ Ioc (0:ℝ) η →
      ⟪e,readE (coefficient r (σD) (σE) z)⟫ = 0) :
    let Y := J.state w Λ (S (w/Λ))
    let P := stressRow (x:=x) (ε:=ε) (J:=J) (w:=w) (Λ:=Λ) (S:=S) e
    let Q := Velocity.stress (calibrated x) Y e
    let j := fun z => (κ/chargeUnit ε) • Y.current z
    let θ := fraction w (expand Λ (outsideRegion v))
    ∀ᵐ z, θ z ∈ Ioc 0 η →
      g (θ z) * fieldDiv P z - h (θ z) * fieldDiv Q z = ⟪e,j z⟫ := by
  intro Y P Q j θ
  obtain ⟨y,u⟩ := exists_current d
  have q := (current_active d.profile.data y u).1
  filter_upwards [Release.projection σD σE r p,o,a] with z i l t m
  have f := i (l m) e
  rw [t m,Velocity.response,← pressure_equation (d:=d) m.1] at f
  unfold j
  rw [real_inner_smul_right]
  exact scalar_balance q f (k _ m).1 (k _ m).2

set_option maxHeartbeats 600000 in
theorem cold_positive
    (r : Physical d L hi α K) (p : b.Q ≤ L)
    (hs : 0 ≤ s) (ht : 0 ≤ t) {e : Space} (n : ‖e‖ = 1) (w₁ : 0 < δ) :
    ∃ᵐ z ∂volume, fraction w (expand Λ (outsideRegion v)) z ∈ Ioc 0 δ ∧
      ⟪e,readE (coefficient r s t z)⟫ ≠ 0 := by
  intro f
  obtain ⟨o,y,j⟩ := plane_region v d.length
  obtain ⟨η,q,l,m⟩ := plane_gate b r w₁
  obtain ⟨h,g,κ,a,k⟩ := Reciprocal.test_weights x s t hs ht q.1 q.2
  obtain ⟨C,u,A,i,D,b,v₁⟩ := vacuum_stress (d:=d) n
  obtain ⟨cj,kj,dj,zj⟩ := solenoidal_flow (d:=d) (κ/chargeUnit ε)
  rw [pRow_eq (d:=d)] at v₁
  have eq := plane_balance s t r p k e m (by
    filter_upwards [f] with z w₁ m₁
    exact by_contra fun u => w₁ ⟨⟨m₁.1,m₁.2.trans l⟩,u⟩)
  refine exclude w d.width _ o y j e n a (row_smooth (d:=d) e) (stress_smooth (d:=d) e)
    cj kj dj zj i u (lt_min b q.1) ?_ eq
  intro z h
  obtain ⟨r,s,t⟩ := v₁ z (h.trans (min_le_left _ _))
  have g := (Mollifier.range d.width (expand Λ (outsideRegion v)) z).1
  have b := h.trans (min_le_right _ _)
  exact ⟨r,s,weighted_row g b a r s t (fun x => (k _ ⟨x,b⟩).2)⟩

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
