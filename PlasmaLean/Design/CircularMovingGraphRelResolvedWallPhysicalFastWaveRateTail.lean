/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastCompositeActual
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveUniform
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveCharged

/-! # Exponential saturation of the two current carriers -/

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
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

namespace Fast.Wave.Release
open Onset Onset.Relaxation WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
variable {t s C H : ℝ} {Y : ℝ → RelJump.Square}

open Angular
variable {a : Preparation} {Z : Zone a c 1} {q R G : ℝ} {Ω : Set Space} {D : Data}
    (l : SpatialLaunch Z q R G K Ω D)

include l in
theorem tail_point (i : Fin 6) (hs : 0 ≤ s) (ht : 0 ≤ t) {u : ℝ}
    (hu : 0 ≤ u) (m : R ^ 3 * u ≤ s) (z : Species.Phase) (j : z.2.2 ≠ 0) :
    |Relaxation.radial Z q D i (lost (s * t)) z - Relaxation.radial Z q D i (fun _ => 1) z| ≤
      Real.exp (-u * t) * envelope Z q D z := by
  have h := norm_pos_iff.mpr j
  have g := dominates (Z:=Z) (q:=q) (Y:=D) (i:=i)
    (f:=fun _ => 1) (fun _ _ => by simp) z
  obtain ⟨_,_,p⟩ := piece_ball l
  by_cases y : piece Z q D .dipole z.2.1 z.1 z.2.2 = 0
  · simp only [Relaxation.radial,y,mul_zero,sub_zero,abs_zero]
    exact mul_nonneg (Real.exp_pos _).le (Angular.envelope_nonneg ..)
  have k := (p _ _ _ _ y).2
  have r := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.le k 3) hu).trans m
  have v : u ≤ 2 / ‖z.2.2‖ ^ 3 * s := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    nlinarith only [r,hs]
  have b : -(2 / ‖z.2.2‖ ^ 3) * (s * t) ≤ -u * t := by
    rw [← mul_assoc,neg_mul]
    exact mul_le_mul_of_nonneg_right (neg_le_neg v) ht
  rw [show Relaxation.radial Z q D i (lost (s * t)) z - Relaxation.radial Z q D i (fun _ => 1) z =
      -(Real.exp (-(2 / ‖z.2.2‖ ^ 3) * (s * t))) * Relaxation.radial Z q D i (fun _ => 1) z from by
    unfold Relaxation.radial lost
    ring,abs_mul,abs_neg,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (Real.exp_le_exp.mpr b) g (abs_nonneg _) (Real.exp_pos _).le

include l in
theorem tail_cost (i : Fin 6) (hs : 0 ≤ s) (ht : 0 ≤ t) {u : ℝ}
    (hu : 0 ≤ u) (m : R ^ 3 * u ≤ s) :
    ‖Relaxation.response l i (s * t) - Relaxation.share l i‖ ≤ Real.exp (-u * t) *
      (Angular.size (envelope Z q D) * Real.sqrt (flowCost (charges q) R)) := by
  have v := envelope_memLp l 2
  have g := lost_mem l i (mul_nonneg hs ht)
  have b := full_mem l i
  rw [Relaxation.response,Relaxation.share,subtract q R g b,add_sub_cancel_left,← mul_assoc]
  apply Onset.current_cost
  refine ⟨g.sub b,?_⟩
  rw [Angular.size_eq (g.sub b),Angular.size_eq v]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(g.sub b).coeFn_toLp,v.coeFn_toLp,ae_polar] with z w e j
  rw [w,e,Pi.sub_apply,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Angular.envelope_nonneg ..)]
  exact tail_point l i hs ht hu m z j

end Fast.Wave.Release

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
