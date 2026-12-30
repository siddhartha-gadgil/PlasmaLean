/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVacuumGateCount

/-! # The electron-number threshold switches off all six components near vacuum -/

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


open Rel.Transfer Rel.Kernel.Local.Reaction

theorem low_electrons (b : Family J x (chargeUnit ε) M 10) :
    ∃ δ > (0:ℝ), ∀ {W : Set Space} {w Λ L F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
      {S : ℝ → Ray.MatrixField} {rate : Fin 6 → ℝ → ℝ}
      (d : BalancedPulse b W S w Λ L F hi rate),
      let s := Sensors.radial _ b.box F hi
      ∀ᵐ z, gasFraction v w Λ z ≤ δ → s.v.electrons (atPoint d.profile.data.total z) ≤ 0.6 := by
  let V := volume.real (closedBall (0:Space) b.Rₘ)
  have hv : 0 ≤ V := ENNReal.toReal_nonneg
  obtain ⟨δ,l,q⟩ := low_fraction b (show 0 < 0.6 / (V+1) by positivity)
  refine ⟨δ,l,?_⟩
  intro W w Λ L F hi S rate d s
  filter_upwards [sensor_box d,RelFiber.curry_ae ENNReal.one_ne_top d.profile.data.total,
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
      {S : ℝ → Ray.MatrixField} {rate : Fin 6 → ℝ → ℝ}
      (d : BalancedPulse b W S w Λ L F hi rate),
      ∀ᵐ z, fraction w (expand Λ (outsideRegion v)) z ≤ δ →
        ∀ᵐ y ∂Species.μ, reaction₀ d (z,y) = 0 := by
  obtain ⟨δ,p,u⟩ := low_electrons b
  refine ⟨δ,p,?_⟩
  intro W w Λ L F hi S rate d
  let s := Sensors.radial _ b.box F hi
  filter_upwards [u d,reaction₀_law d] with z m h hz
  have j : (s.v.electrons (atPoint d.profile.data.total z)-0.6)*(0.15)⁻¹ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (m hz)) (by positivity)
  filter_upwards [h] with y e
  rw [e,Sensors.law,Rel.Transfer.Window.physicalGate,
    Real.smoothTransition.zero_of_nonpos j,mul_zero,zero_mul,zero_mul,zero_mul]

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
