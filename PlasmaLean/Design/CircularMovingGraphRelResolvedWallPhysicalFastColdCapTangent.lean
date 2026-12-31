/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdCapVolume

/-! # A global quadratic minorant for the mollifier -/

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
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

open InnerProductSpace Mollifier.Residual
open Forms
namespace Cap
variable {O : Set Space} {d n₀ : ℝ} {z₀ y₀ p n : Space} {h q₀ B t ξ : ℝ} {b : Surface O} {f : Space → ℝ} {V : Space → Space}

/-- The line tangent to the radial profile at squared radius 2/3
lies below it on the whole ball. -/
theorem tangent_scalar (a : 1 ≤ t) : 9 - 2*t ≤ t * Real.exp (3-t) := by
  rcases le_total t 3 with m|m
  · have q : 0 ≤ 3-t := by linarith
    have h := Real.sum_le_exp_of_nonneg q 5
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ t))
    have i : 0 ≤ (2-(3-t))*(3-t)^2*((3-t)^2+3*(3-t)+6) :=
      mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)
    linarith only [i]
  rcases le_total t 6 with i|i
  · have z := pow_le_pow_left₀ (show 0 ≤ (3-t)/3+1 from by linarith)
      (Real.add_one_le_exp ((3-t)/3)) 3
    rw [← Real.exp_natCast_mul,show (↑(3:ℕ):ℝ)*((3-t)/3) = 3-t from by push_cast; ring] at z
    refine le_trans ?_ (mul_le_mul_of_nonneg_left z (by linarith : 0 ≤ t))
    linarith only [mul_nonneg (pow_nonneg (sub_nonneg.mpr m) 3) (show 0 ≤ 9-t from by linarith)]
  exact (show 9-2*t ≤ 0 from by linarith).trans
    (mul_nonneg (by linarith) (Real.exp_pos _).le)

theorem tangent_point (x : Space) (m : x ∈ ball (0:Space) 0.88) :
    7 - 9*‖x‖^2 ≤ Real.exp 3 * Mollifier.bump x := by
  have q := mem_ball_zero_iff.mp m
  have a : 0 < height 1 x := (height_pos zero_lt_one).mpr (by linarith)
  have d : 1 ≤ (height 1 x)⁻¹ := by
    rw [one_le_inv₀ a,height,div_one]; linarith only [sq_nonneg ‖x‖]
  unfold Mollifier.bump expNegInvGlue
  rw [ite_eq_right a.not_ge,← Real.exp_add,← sub_eq_add_neg]
  have h := mul_le_mul_of_nonneg_left (tangent_scalar d) a.le
  rw [← mul_assoc,mul_inv_cancel₀ a.ne',one_mul,mul_sub,mul_left_comm _ 2,mul_inv_cancel₀ a.ne',
    height,div_one] at h
  rw [height,div_one]
  linarith only [h]

end Cap

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
