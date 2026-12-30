/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationSlope

/-! # Integrate the normal Taylor estimate in either orientation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Calibration
open Audit
open scoped Classical ENNReal NNReal
open FiniteLift WallVacuum

namespace Geometry
open Audit.Custom

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {W P : Set Space}
    {b : Audit.Custom.Normal Ψ i} {g f : Label} {r s d : ℝ} {p q : Plane} {x : Space}

theorem slice {F : ℝ → ℝ} {C a : ℝ}
    (c : Continuous F) (k : 0 ≤ C) (g : ℝ)
    (u : ∀ r : ℝ, |r| ≤ |g| → |F r - 2*a*r| ≤ C * r^2) :
    |(∫ r in (0:ℝ)..g, F r) - a*g^2| ≤ C * |g| * g^2 := by
  have v : a*g^2 = ∫ r in (0:ℝ)..g, 2*a*r := by
    rw [intervalIntegral.integral_const_mul,integral_id]
    ring
  rw [v,← intervalIntegral.integral_sub (c.intervalIntegrable _ _)
    ((show Continuous (fun r : ℝ => 2*a*r) from continuous_const.mul continuous_id').intervalIntegrable _ _),← Real.norm_eq_abs]
  suffices ∀ r ∈ Ι (0:ℝ) g, ‖F r - 2*a*r‖ ≤ C*g^2 by
    exact (intervalIntegral.norm_integral_le_of_norm_le_const this).trans_eq (by
      rw [sub_zero]; ring)
  intro r t
  have e : |r| ≤ |g| := by
    change r ∈ Ioc (min 0 g) (max 0 g) at t
    rw [abs_le]
    exact ⟨(le_min (neg_nonpos.mpr (abs_nonneg _)) (neg_abs_le _)).trans t.1.le,
      t.2.trans (max_le (abs_nonneg _) (le_abs_self _))⟩
  rw [Real.norm_eq_abs]
  exact (u r e).trans (mul_le_mul_of_nonneg_left (sq_le_sq.mpr e) k)

theorem cell_int {F : Plane → ℝ} (c : Continuous F) : Integrable F cellMeasure := by
  rw [← angularOpen_volume]
  exact (c.continuousOn.integrableOn_compact compactCell).mono_set
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

theorem row_nonneg (i : CurvedFace) (g : Label) : 0 ≤ weightedRow i g g := by
  refine integral_nonneg fun p => ?_
  rw [mul_assoc]
  exact mul_nonneg (jac_positive i.toClockFace p).le (mul_self_nonneg _)

theorem factor_cont (h : RegularMove Ψ) (i : CurvedFace) {F : Space → ℝ} (c : ContDiff ℝ 2 F) :
    Continuous (factor Ψ i F) := by
  unfold factor
  simp_rw [h.face_area]
  exact ((h.area_smooth i).continuous.mul
    (((c.continuous_fderiv (by norm_num)).comp (h.point_smooth i).continuous).clm_apply
      (h.normal_smooth i).continuous.neg)).div_const _

end Geometry

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
