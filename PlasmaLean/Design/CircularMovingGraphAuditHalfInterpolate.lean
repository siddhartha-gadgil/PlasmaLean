/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditHalfKernel

/-! # Interpolation between the zeroth and first order estimates by a finite split -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.HalfAudit
open WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {f w r s : Label} {U V : Plane → Plane} {E M : ℝ}

private theorem scalar (a b : ℂ) (t : ℝ) (k : FaceMode) :
    ratio t k * ‖t^2 • a + b‖^2 ≤
      t^2 * (halfWeight k ^ 2 * ‖a‖^2) + ‖b‖^2 := by
  have p := zero_lt_one.trans_le (halfWeight_one k)
  unfold ratio
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2) (by positivity)).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith only [mul_nonneg (sq_nonneg t) (sq_nonneg (halfWeight k ^ 2 * ‖a‖ - ‖b‖))]

private def low (a : Mode) (t : ℝ) (k : FaceMode) :=
  (halfWeight k ^ 2 + t ^ 2)⁻¹ • a k

private def high (a : Mode) (t : ℝ) (k : FaceMode) := ratio t k • a k

private theorem split (a : Mode) (t : ℝ) :
    t^2 • low a t + high a t = a := by
  funext k
  have p := zero_lt_one.trans_le (halfWeight_one k)
  simp only [Pi.add_apply,Pi.smul_apply,low,high,ratio,smul_smul,← add_smul]
  rw [show t^2 * (halfWeight k ^ 2 + t ^ 2)⁻¹ +
      halfWeight k ^ 2 / (halfWeight k ^ 2 + t ^ 2) = 1 by field_simp; ring,one_smul]

private theorem optimal (S : Finset FaceMode) (a : Mode) (t : ℝ) :
    t^2 * first S (low a t) + zeroth S (high a t) = energy S a t := by
  rw [first,zeroth,Finset.mul_sum,←Finset.sum_add_distrib,energy]
  apply Finset.sum_congr rfl
  intro k _
  have p := zero_lt_one.trans_le (halfWeight_one k)
  simp only [low,high,ratio,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (halfWeight k ^ 2 + t ^ 2)⁻¹),
    abs_of_nonneg (by positivity : 0 ≤ halfWeight k ^ 2 / (halfWeight k ^ 2 + t ^ 2))]
  field_simp
  ring

/-- Only finite input and output sums occur. No convergence of a multiplier
series or derivatives of the multiplier beyond the first are required. -/
theorem interpolate (S T : Finset FaceMode) {L : Mode → Mode}
    (lin : ∀ (s : ℝ) (a b : Mode), L (s • a + b) = s • L a + L b)
    (zero : ∀ a, zeroth T (L a) ≤ M * zeroth S a)
    (one : ∀ a, first T (L a) ≤ M * first S a) (a : Mode) :
    cost T (L a) ≤ M * cost S a := by
  apply integrate
  intro t
  have e := add_le_add (mul_le_mul_of_nonneg_left (one (low a t)) (sq_nonneg t))
    (zero (high a t))
  rw [mul_left_comm (t^2) M,←mul_add,optimal] at e
  refine le_trans ?_ e
  rw [← split a t,lin,first,zeroth,Finset.mul_sum,←Finset.sum_add_distrib,energy]
  simp only [split]
  exact Finset.sum_le_sum fun k _ => scalar _ _ t k

end Persist.GraphMetric.HalfAudit
end PlasmaLean.Circular.Construction.Flow
