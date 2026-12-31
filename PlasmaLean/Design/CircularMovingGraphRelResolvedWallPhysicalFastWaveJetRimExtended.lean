/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetRimCompact

/-! # A common lower bound also covers either independently saturated channel -/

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

open Onset.Sensor Onset.Skew
variable {δ σ κ : ℝ} {h g : ℝ → ℝ} (D : Set Space) (e : Space)


theorem approximate_exposure (U : ℝ≥0∞) :
    ∃ f : ℕ → ℝ, Tendsto (fun n => ENNReal.ofReal (f n)) atTop (𝓝 U) := by
  by_cases h : U = ⊤
  · subst U
    exact ⟨fun n => n,ENNReal.tendsto_ofReal_nhds_top.mpr tendsto_natCast_atTop_atTop⟩
  exact ⟨fun _ => U.toReal,by simp only [ENNReal.ofReal_toReal h]; exact tendsto_const_nhds⟩

theorem extended_floor (r : Physical d L hi α K) (p : b.Q ≤ L) (q : 0 < δ) :
    let D := Sensor.rim v w Λ δ
    ∃ m > (0:ℝ), ∀ X Y : ℝ≥0∞, ∀ e : Space, ‖e‖ = 1 → ∀ s ≥ (0:ℝ), ∀ t ≥ (0:ℝ),
      m*(1+(s+t)*‖rateRead d D e‖) ≤ ‖Sensor.probe D e (extendedJet r s t X Y)‖ := by
  intro D
  obtain ⟨m,z,g⟩ := prediction_floor r p q
  refine ⟨m,z,?_⟩
  intro X Y e n s i t l
  obtain ⟨x,h⟩ := approximate_exposure X
  obtain ⟨y,k⟩ := approximate_exposure Y
  have j : Tendsto (fun n => prediction r s t (x n) (y n)) atTop (𝓝 (extendedJet r s t X Y)) :=
    tendsto_const_nhds.add (transition_limit r p h k)
  exact ge_of_tendsto ((Sensor.probe D e).continuous.continuousAt.tendsto.comp j).norm
    (Eventually.of_forall fun N => g (x N) (y N) e n s i t l)

theorem ordinary_pair (r : Physical d L hi α K) (s t x y : ℝ) :
    prediction r s t x y = extendedJet r s t (ENNReal.ofReal x) (ENNReal.ofReal y) := by
  have h : pairSpectrum x y = exposurePair (ENNReal.ofReal x) (ENNReal.ofReal y) := by
    unfold pairSpectrum exposurePair Onset.Exposure.Spectrum.finite
    congr 1
    · funext i
      by_cases a : i = 1
      · simp [exposures,a,ENNReal.toReal_ofReal',max_comm]
      by_cases b : i = 4 <;> simp [exposures,a,b,ENNReal.toReal_ofReal',max_comm]
    ext i
    by_cases a : i = 1
    · simp [exposures,a]
    by_cases b : i = 4 <;> simp [exposures,a,b]
  rw [prediction,transition,h]
  rfl

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
