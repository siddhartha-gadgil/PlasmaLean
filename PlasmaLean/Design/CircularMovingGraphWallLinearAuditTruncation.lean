/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditCommon
public import PlasmaLean.Design.CircularMovingGraphWallL2Limits
public import PlasmaLean.Design.CircularMovingGraphWallL2Dual

/-! # Approximation by bounded-energy lifts of weighted truncations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Audit

variable {i : CurvedFace} {f : Surface}

theorem coefficient_square (i : CurvedFace) (f : Surface) (k : FaceMode) :
    ‖WallLinear.coefficients i f k‖^2 = R k 0 * ‖loadCoeff (WallL2.weighted i f) k‖^2 := by
  have e : areaSpeed i f = WallL2.weighted i f := by
    funext z
    simp [areaSpeed,WallL2.weighted,WallL2.weight]
    ring
  rw [WallLinear.coefficients,e,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (zero_le_one.trans (Frequency.one_le k 0))]

theorem radius_le (k : FaceMode) : R k 0 ≤ 2*halfWeight k := by
  have h := halfWeight_one k
  apply le_of_sq_le_sq _ (by linarith)
  have t : halfWeight k ^ 2 = 1+(k.1:ℝ)^2+(k.2:ℝ)^2 := Real.sq_sqrt (by positivity)
  rw [mul_pow,t]
  simp only [Frequency.R,Prod.fst_zero,Prod.snd_zero,Int.cast_zero,sub_zero]
  nlinarith [sq_abs (k.1:ℝ),sq_abs (k.2:ℝ),sq_nonneg (|(k.1:ℝ)| - |(k.2:ℝ)|),
    sq_nonneg (|(k.1:ℝ)|-1),sq_nonneg (|(k.2:ℝ)|-1)]

theorem half_iff : Half i f ↔ WallL2.Half i f := by
  simp only [Half,coefficient_square,WallL2.Half]
  constructor
  · intro h
    exact h.of_nonneg_of_le (fun k => mul_nonneg (zero_le_one.trans (halfWeight_one k))
      (sq_nonneg _)) (fun k => mul_le_mul_of_nonneg_right (WallL2.weight_bound k) (sq_nonneg _))
  intro h
  apply (h.mul_left 2).of_nonneg_of_le
    (fun k => mul_nonneg (zero_le_one.trans (Frequency.one_le k 0)) (sq_nonneg _))
  intro k
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (radius_le k) (sq_nonneg _)

theorem mode_cost (h : Half i f) (S : Finset FaceMode) :
    modeMass S (loadCoeff (WallL2.weighted i f)) ≤ 2*i.loadHalf f := by
  rw [WallL2.cost,← tsum_mul_left]
  apply le_trans _ (((half_iff.mp h).mul_left 2).sum_le_tsum S
    (fun k _ => mul_nonneg zero_le_two (mul_nonneg (zero_le_one.trans (halfWeight_one k))
      (sq_nonneg _))))
  apply Finset.sum_le_sum
  intro k _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (radius_le k) (sq_nonneg _)

theorem truncation_eq (i : CurvedFace) (f : Surface) (S : Finset FaceMode) :
    polynomial i (WallL2.modes S) (loadCoeff (WallL2.weighted i f)) = WallL2.truncate i f S := by
  funext q
  simp only [polynomial,WallL2.truncate,WallL2.approx,WallL2.weight,CurvedFace.fluxWeight,
    Pi.mul_apply,div_eq_mul_inv]
  rw [mul_comm (i.speed q),mul_comm]

theorem approximation (i : CurvedFace) (f : Surface) :
    Tendsto (fun S => surface (WallL2.truncate_smooth i f S).continuous) atTop (𝓝 f) := by
  have t := WallL2.truncate_tendsto i (Lp.memLp f)
  have e : (Lp.memLp f).toLp f = f := Lp.ext (Lp.memLp f).coeFn_toLp
  rw [e] at t
  exact t

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
