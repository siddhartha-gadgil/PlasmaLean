/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetRimSignal

/-! # Quantitative polarization separation on each extended limiting profile -/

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
open Sensor

def reading (r : Physical d L hi α K) (a : Spectrum) (D : Set Space) :
    Space →L[ℝ] Readout D :=
  (probeFamily D).flip ((-2:ℝ) • responseAt r a)

theorem separation (r : Physical d L hi α K) (p : b.Q ≤ L) (q : 0 < δ)
    (j : a.Fixed) :
    let D := Sensor.rim v w Λ δ
    Skew.Separated (reading r a D) (rateRead d D) := by
  intro D
  refine ⟨?_,fun f _ i h => pair_pure d _ f i h,?_⟩
  · intro e n s u t v
    have h := detect r p j u v n q e (Or.inl rfl)
    rw [offset,map_add,map_smul _ s,map_smul _ t] at h
    exact h
  intro e n h f σ i
  have g := detect r p j i.1 (sub_nonneg.mpr i.2) n q f (Or.inr h)
  rw [offset,map_add,map_smul _ σ,map_smul _ (1-σ)] at g
  exact g

theorem tangent (r : Physical d L hi α K) (s t : ℝ) :
    (-2:ℝ) • Relaxation.tangent d.profile.data s t = offset d s t := by
  rw [tangent_jet r,jet_zero,jet,coefficient,smul_add,add_sub_cancel_right,
    smul_inv_smul₀ (by norm_num : (-2:ℝ) ≠ 0)]
  rfl

theorem floor (r : Physical d L hi α K) (p : b.Q ≤ L) (q : 0 < δ)
    (j : a.Fixed) :
    let D := Sensor.rim v w Λ δ
    ∃ m > (0:ℝ), ∀ e : Space, ‖e‖ = 1 → ∀ s ≥ (0:ℝ), ∀ t ≥ (0:ℝ),
      m*(1+(s+t)*‖rateRead d D e‖) ≤
        ‖Sensor.probe D e (Relaxation.tangent d.profile.data s t + responseAt r a)‖ := by
  intro D
  obtain ⟨m,h,k⟩ := Skew.floor (separation r p q j)
  refine ⟨m/2,by positivity,?_⟩
  intro e n s i t l
  have f := k e n s i t l
  rw [show m/2*(1+(s+t)*‖rateRead d D e‖) = m*(1+(s+t)*‖rateRead d D e‖)/2 by ring,
    div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm _ (2:ℝ)]
  refine f.trans_eq ?_
  rw [← show ‖(-2:ℝ)‖ = 2 from by norm_num,← norm_smul,← map_smul,smul_add,
    tangent r,offset,map_add,map_add,map_smul,map_smul,add_comm]
  rfl

end Strip
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
