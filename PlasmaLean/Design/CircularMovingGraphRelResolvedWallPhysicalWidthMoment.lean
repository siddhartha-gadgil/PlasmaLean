/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalWidthInstalled
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularCold

/-! # Calibrated number and pressure at every cooled scale -/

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

open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint Occupation.Variable Orbit
open WallDiffusion Fast Fast.Charged

namespace Width
variable {r s t δ l A C : ℝ}

open Onset.Velocity

private theorem energy_interval (p : 0 < l) (u : l ≤ 1) (a : Matched.Seed) (y : Space) :
    l * Collision.H a.mass y ≤ Collision.H a.mass (l • y) ∧
    Collision.H a.mass (l • y) ≤ Collision.H a.mass y := by
  have k := pow_le_one₀ p.le u (n:=2)
  have m := a.mass_pos
  constructor
  · apply le_of_sq_le_sq _ (Collision.H_pos m _).le
    rw [mul_pow,Collision.H_sq,Collision.H_sq,norm_smul,Real.norm_of_nonneg p.le,
        mul_pow,mul_add]
    exact add_le_add_left (mul_le_of_le_one_left (sq_nonneg _) k) _
  · apply le_of_sq_le_sq _ (Collision.H_pos m _).le
    rw [Collision.H_sq,Collision.H_sq,norm_smul,Real.norm_of_nonneg p.le,mul_pow]
    exact add_le_add_right (mul_le_of_le_one_left (sq_nonneg _) k) _

theorem pressure_moment (p : 0 < l) (u : l ≤ 1) (a : Matched.Seed) :
    R a.law a.mass 1 ≤ R a.law a.mass l ∧
    l * R a.law a.mass l ≤ R a.law a.mass 1 := by
  unfold R radiusMoment
  rw [← mul_div_assoc,← integral_const_mul]
  have m := a.mass_pos
  constructor
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    apply integral_mono (R_int a _) (R_int a _)
    intro y
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simp only [Layer.reciprocal,one_smul,← one_div]
    exact one_div_le_one_div_of_le (Collision.H_pos m _) (energy_interval p u a y).2
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    apply integral_mono ((R_int a _).const_mul _) (R_int a _)
    intro y
    dsimp only
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold Layer.reciprocal
    rw [one_smul,← div_eq_mul_inv,← one_div]
    rw [div_le_div_iff₀ (Collision.H_pos m _) (Collision.H_pos m _),one_mul]
    exact (energy_interval p u a y).1

theorem total_interval (p : 0 < l) (u : l ≤ 1) (x : Zone v.a c 1) :
    32 ≤ ((calibrated x).moments l).total ∧
    l * ((calibrated x).moments l).total ≤ 32 := by
  have h := calibrated_total x
  let a := calibrated x
  obtain ⟨d,D⟩ := pressure_moment p u a.D
  obtain ⟨t,T⟩ := pressure_moment p u a.T
  obtain ⟨e,E⟩ := pressure_moment p u a.E
  rw [← h]
  change (a.moments 1).total ≤ (a.moments l).total ∧
    l * (a.moments l).total ≤ (a.moments 1).total
  simp only [Moments.total,Mixture.moments]
  constructor
  · linarith only [d,t,e]
  · linarith only [D,T,E]

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
