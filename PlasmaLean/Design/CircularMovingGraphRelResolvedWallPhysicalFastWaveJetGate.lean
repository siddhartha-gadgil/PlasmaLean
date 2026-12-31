/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveSeed
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVacuumGateNumber
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularPlaneBound

/-! # Extinction of the physical source in a common cold rim -/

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

variable {δ : ℝ}

theorem low_electrons (b : Family J x (chargeUnit ε) M 10) :
    ∃ δ > (0:ℝ), ∀ {W : Set Space} {w Λ L F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
      {S : ℝ → Ray.MatrixField} {d : Loaded b W S w Λ} {α : Fin 6 → ℝ}
      {K : ℝ} (_r : Physical d L hi α K),
      let s := Sensors.radial _ b.box F hi
      ∀ᵐ z, gasFraction v w Λ z ≤ δ → s.v.electrons (atPoint d.profile.data.total z) ≤ 0.6 := by
  let V := volume.real (closedBall (0:Space) b.Rₘ)
  have hv : 0 ≤ V := ENNReal.toReal_nonneg
  obtain ⟨δ,l,q⟩ := low_fraction b (show 0 < 0.6 / (V+1) by positivity)
  refine ⟨δ,l,?_⟩
  intro W w Λ L F hi S d α K r s
  filter_upwards [sensor_box r,RelFiber.curry_ae ENNReal.one_ne_top d.profile.data.total,
    Measure.ae_ae_of_ae_prod d.profile.data.law] with z h j k a
  rw [← s.v.electrons_eq h.1,(s.counts h.1 2).1]
  have o : V * (0.6 / (V+1)) ≤ 0.6 := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  refine le_trans (small_integral ?_) o
  filter_upwards [species_ae (EventuallyEq.trans j k) 2] with p y
  change atPoint d.profile.data.total z (2,p) = _ at y
  rw [y]
  have h₁ := (d.initial.cap (z,2,p)).1
  have h₂ := q d.profile d.width z a (2,p)
  refine ⟨⟨mul_nonneg (s.v.input p).1 h₁,
    (mul_le_of_le_one_left h₁ (s.v.input p).2).trans h₂⟩,?_⟩
  exact fun t => (d.initial.support (z,2,p) (right_ne_zero_of_mul t)).2

/-- A fixed near-vacuum collar for the whole family. Its fractional depth
is independent of both length scales, the rates and the cutoff. -/
theorem low_reaction (b : Family J x (chargeUnit ε) M 10) :
    ∃ δ > (0:ℝ), ∀ {W : Set Space} {w Λ L F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
      {S : ℝ → Ray.MatrixField} {d : Loaded b W S w Λ} {α : Fin 6 → ℝ}
      {K : ℝ} (r : Physical d L hi α K),
      ∀ᵐ z, fraction w (expand Λ (outsideRegion v)) z ≤ δ →
        ∀ᵐ y ∂Species.μ, launchReaction r (z,y) = 0 := by
  obtain ⟨δ,p,u⟩ := low_electrons b
  refine ⟨δ,p,?_⟩
  intro W w Λ L F hi S d α K r
  let s := Sensors.radial _ b.box F hi
  filter_upwards [u r,launchReaction_law r] with z m h hz
  have j : (s.v.electrons (atPoint d.profile.data.total z)-0.6)*(0.15)⁻¹ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (m hz)) (by positivity)
  filter_upwards [h] with y e
  rw [e,Sensors.law,Rel.Transfer.Window.physicalGate,
    Real.smoothTransition.zero_of_nonpos j,mul_zero,zero_mul,zero_mul,zero_mul]

theorem plane_gate (b : Family J x (chargeUnit ε) M 10)
    {d : Loaded b W S w Λ} (r : Physical d L hi α K) (a : 0 < δ) :
    ∃ η ∈ Ioc (0:ℝ) 1, η ≤ δ ∧
    ∀ᵐ z, fraction w (expand Λ (outsideRegion v)) z ∈ Ioc (0:ℝ) η →
      ∀ᵐ u ∂Species.μ, launchReaction r (z,u) = 0 := by
  obtain ⟨q,i,u⟩ := low_reaction b
  refine ⟨min 1 (min δ q),⟨lt_min one_pos (lt_min a i), min_le_left _ _⟩,
    (min_le_right _ _).trans (min_le_left _ _),?_⟩
  filter_upwards [u r] with z h p
  exact h (p.2.trans ((min_le_right _ _).trans (min_le_right _ _)))

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
