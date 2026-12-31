/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionCorners

/-! # Cubic absolute error for the electric energy at every rate -/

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


open Spectral.Full (realTime)

def electricGain (d : Loaded b W S w Λ) (A : Fin 6 → ℝ≥0∞) :=
  pressureUnit * SI.light^3 / 2 * ‖Moment.endpoint d.profile.data A‖^2

theorem gain_estimate (d : Loaded b W S w Λ) (p : b.Q ≤ L)
    (hi : Rel.Collision.A+7000 ≤ F) :
    ∃ C > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∀ {K : ℝ} (r : Physical d L hi α K), ∀ t ∈ Icc (0:ℝ) 10,
      |totalJoules r t - electricGain d (realTime α t) * t^2| ≤ C*t^3 := by
  obtain ⟨H,u,f⟩ := uniform_quadratic d p hi
  obtain ⟨B,k⟩ := isCompact_univ.exists_bound_of_continuousOn
    (Moment.endpoint_cont d.profile.data).continuousOn
  let A := (1+‖Onset.project‖)*H
  let P := pressureUnit * SI.light^3 / 2
  have v : 0 < A := by unfold A; positivity
  have w : 0 < P := by norm_num [P,pressureUnit,Fusion.keV,SI.light]
  have n := (norm_nonneg _).trans (k 0 (mem_univ _))
  refine ⟨P*A*(10*A+2*B),by positivity,?_⟩
  intro α h K r t i
  let E := Onset.project (actual r t)
  let X := Moment.endpoint d.profile.data (realTime α t)
  have a : ‖E - t • X‖ ≤ A*t^2 := by
    have j := (Onset.project.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (f α h r t i).1 (norm_nonneg _))
    rw [map_sub,map_sub,launch_magnetic d,sub_zero,map_smul,Relaxation.profile,map_add,
      project_average _ _ (mul_nonneg (h 0) i.1),project_average _ _ (mul_nonneg (h 2) i.1)] at j
    unfold E X
    rw [Moment.endpoint_real _ h i.1]
    apply j.trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) u.le) (sq_nonneg _)
  have g := (abs_norm_sub_norm_le ..).trans a
  have q : ‖t • X‖ ≤ B*t := by
    rw [norm_smul,Real.norm_of_nonneg i.1,mul_comm]
    exact mul_le_mul_of_nonneg_right (k _ (mem_univ _)) i.1
  have b : ‖E‖ + ‖t • X‖ ≤ (10*A+2*B)*t := by
    have j := mul_le_mul_of_nonneg_left i.2 (mul_nonneg v.le i.1)
    linarith only [j,q,(abs_le.mp g).2]
  have e : totalJoules r t - electricGain d (realTime α t) * t^2 =
      P * ((‖E‖-‖t • X‖)*(‖E‖+‖t • X‖)) := by
    rw [totalJoules_eq r i,electricGain,norm_smul,Real.norm_of_nonneg i.1]
    unfold X E P
    ring
  rw [e,abs_mul,abs_of_pos w,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul g b (by positivity) (by positivity)) w.le).trans_eq
    (by ring)

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
