/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalWidthMoment

/-! # How much the cooling step can increase the density -/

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

variable {θ P : ℝ} {D : Space →ₗ[ℝ] Space}

/-- The pressure after taking the trace controls the mass from both sides. -/
theorem number_squeeze (x : Zone v.a c 1) (h : l ∈ Ioc (0 : ℝ) 1)
    (k : 0 ≤ P + thirdTrace D) :
    (P + thirdTrace D) / (32 * l) ≤ (calibrated x).number l P D ∧
    (calibrated x).number l P D ≤ (P + thirdTrace D) / (32 * l ^ 2) := by
  obtain ⟨p,u⟩ := h
  obtain ⟨i,j⟩ := total_interval p u x
  have m := ((calibrated x).moments l).total_pos
  unfold Mixture.number Moments.count
  constructor
  · apply div_le_div_of_nonneg_left k (by positivity)
    linarith only [mul_le_mul_of_nonneg_left j p.le]
  apply div_le_div_of_nonneg_left k (by positivity)
  linarith only [mul_le_mul_of_nonneg_left i (sq_nonneg l)]

private theorem polynomial_cap (p : 0 ≤ l) : l ^ 3 * (1 - l ^ 2) ≤ 0.186 := by
  let z := Real.sqrt (3 / 5)
  have h : z ^ 2 = 3 / 5 := Real.sq_sqrt (by norm_num)
  have a : 0 < z := by unfold z; positivity
  have b : z ≤ 0.775 := by nlinarith
  have i := mul_nonneg (sq_nonneg (l-z))
    (show 0 ≤ l ^ 3 + 2*z*l^2 + 0.8*l + 0.4*z from by positivity)
  linarith only [b,i,congrArg (fun t : ℝ => t*l^3) h,congrArg (fun t : ℝ => t*z*l^2) h,
    congrArg (fun t : ℝ => t*z) h]

/-- The increase over the local gas fraction is at most 0.186 even
without a positive lower bound on the momentum scale. -/
theorem cooling_increase (t : 0 ≤ θ) (h : l ∈ Ioc (0 : ℝ) 1) (a : θ / l ^ 5 ≤ 1) :
    θ / l ^ 2 - θ ≤ 0.186 ∧ θ / l ^ 2 ≤ θ ^ ((3 : ℝ) / 5) := by
  obtain ⟨p,u⟩ := h
  have z := (div_le_iff₀ (pow_pos p 5)).mp a
  rw [one_mul] at z
  constructor
  · calc
      _ = θ * ((1-l^2) / l^2) := by field_simp
      _ ≤ l^5 * ((1-l^2) / l^2) := mul_le_mul_of_nonneg_right z
        (div_nonneg (sub_nonneg.mpr (pow_le_one₀ p.le u)) (sq_nonneg _))
      _ = l^3 * (1-l^2) := by field_simp
      _ ≤ _ := polynomial_cap p.le
  apply le_of_pow_le_pow_left₀ (n:=5) (by norm_num) (Real.rpow_nonneg t _)
  rw [← Real.rpow_mul_natCast t, show (3 : ℝ) / 5 * (↑(5 : ℕ)) = ↑(3 : ℕ) by norm_num,
    Real.rpow_natCast]
  calc
    _ = θ ^ 3 * (θ / l ^ 5) ^ 2 := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) a)

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
