/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Tannery

public import PlasmaLean.Design.CircularMovingGraphWallReviewGaussianTail

/-! # Fourier trace norms and the normal difference quotient -/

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
namespace HalfAudit.Gaussian
open Metric
open scoped ENNReal NNReal

/-- The actual damped modes at signed distance t. -/
def coeff (χ : ℝ → ℝ) (a : FaceMode → ℂ) (t : ℝ) (k : FaceMode) :=
  (χ t * multiplier t k) • a k

/-- Half-order trace discrepancy squared. -/
def discrepancy (χ : ℝ → ℝ) (a : FaceMode → ℂ) (t : ℝ) :=
  halfCost (coeff χ a t - a)

/-- Squared negative-half-order norm of the normal difference quotient. -/
def quotient (χ : ℝ → ℝ) (a : FaceMode → ℂ) (t : ℝ) :=
  ∑' k, (halfWeight k)⁻¹ * ‖t⁻¹ • (coeff χ a t k - a k)‖^2

theorem standard (t : ℝ) (k : FaceMode) :
    multiplier t k = gauss (halfWeight k * t) := by
  rw [multiplier,gauss,mul_pow,mul_comm (halfWeight k ^ 2),
    show halfWeight k ^ 2 = 1+(k.1:ℝ)^2+(k.2:ℝ)^2 from Real.sq_sqrt (by positivity)]

theorem standard_small (x : ℝ) :
    |gauss x - 1| ≤ 1 ∧ |gauss x - 1| ≤ |x| ∧ |gauss x - 1| ≤ x^2 := by
  have e := add_one_le_exp (-(x^2))
  have p := exp_pos (-(x^2))
  have t : exp (-(x^2)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  rw [gauss,abs_of_nonpos (sub_nonpos.mpr t)]
  exact ⟨by linarith,by
    rcases le_total |x| 1 with h|h
    · nlinarith [sq_abs x,abs_nonneg x]
    linarith,by linarith⟩

theorem coeff_norm {χ : ℝ → ℝ} (a : FaceMode → ℂ) {t : ℝ} (w : χ t = 1) (k : FaceMode) :
    ‖coeff χ a t k - a k‖ = |gauss (halfWeight k*t)-1| * ‖a k‖ := by
  rw [coeff,w,one_mul,standard,← Real.norm_eq_abs,← norm_smul]
  simp [sub_smul]

theorem coeff_first {χ : ℝ → ℝ} (a : FaceMode → ℂ) {t : ℝ} (w : χ t = 1) (k : FaceMode) :
    ‖t⁻¹ • (coeff χ a t k - a k)‖ ≤ halfWeight k * ‖a k‖ ∧
    ‖t⁻¹ • (coeff χ a t k - a k)‖ ≤ (halfWeight k)^2 * |t| * ‖a k‖ := by
  have z := zero_lt_one.trans_le (halfWeight_one k)
  by_cases e : t = 0
  · simp [e,mul_nonneg z.le (norm_nonneg _)]
  rw [norm_smul,Real.norm_eq_abs,abs_inv,coeff_norm a w,← mul_assoc]
  obtain ⟨_,l,s⟩ := standard_small (halfWeight k*t)
  rw [abs_mul,abs_of_pos z] at l
  constructor
  · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rwa [inv_mul_le_iff₀ (abs_pos.mpr e),mul_comm |t|]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [inv_mul_le_iff₀ (abs_pos.mpr e)]
  exact s.trans_eq (by rw [mul_pow,← mul_assoc,mul_comm |t|,mul_assoc,← sq,sq_abs])

end HalfAudit.Gaussian
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
