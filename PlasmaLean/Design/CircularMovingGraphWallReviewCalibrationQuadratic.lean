/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationTaylor

/-! # Cancellation of the first-order error in the transported field comparison -/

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

namespace Bulk

def budget (K C : ℝ) := 2 * (6 + K + 6*C^2)

theorem cost {Z Q : Space} {J K h C : ℝ} (k : 0 ≤ K) (m : 0 ≤ C)
    (p : 0 ≤ h) (s : h ≤ 1) (j : 1/2 ≤ J) (t : |J-1| ≤ K*h)
    (e : ‖Z-Q‖ ≤ h*(‖Q‖+C*h)) :
    |‖Z‖^2/J - ‖Q‖^2| ≤ budget K C * (h*‖Q‖^2 + h^3) := by
  let b := ‖Q‖+C*h
  have l : ‖Q‖ ≤ b := le_add_of_nonneg_right (mul_nonneg m p)
  have a := (norm_nonneg _).trans l
  have d : |‖Z‖ - ‖Q‖| ≤ h*b := (abs_norm_sub_norm_le _ _).trans e
  have u : ‖Z‖ + ‖Q‖ ≤ 3*b := by
    linarith only [(le_abs_self _).trans d,l,mul_le_mul_of_nonneg_right s a]
  have r : |‖Z‖^2 - ‖Q‖^2| ≤ 3*h*b^2 := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact (mul_le_mul u d (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have c : b^2 ≤ 2*‖Q‖^2 + 2*C^2*h^2 := by
    unfold b
    nlinarith only [sq_nonneg (‖Q‖-C*h)]
  have w : |(J-1)*‖Q‖^2| ≤ K*h*‖Q‖^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg ‖Q‖)]
    exact mul_le_mul_of_nonneg_right t (sq_nonneg _)
  have pj : 0 < J := by linarith
  rw [div_sub' pj.ne',abs_div,abs_of_pos pj,div_le_iff₀ pj]
  apply le_trans _ (mul_le_mul_of_nonneg_left j (show 0 ≤ budget K C * (h*‖Q‖^2+h^3) by
    unfold budget
    positivity))
  rw [show ‖Z‖^2 - J * ‖Q‖^2 = (‖Z‖^2 - ‖Q‖^2) - (J-1)*‖Q‖^2 by ring]
  apply (abs_sub _ _).trans
  unfold budget
  linarith only [r,w,mul_le_mul_of_nonneg_left c p,
    show 0 ≤ C^2*h*‖Q‖^2 by positivity,show 0 ≤ K*h^3 by positivity,
    show 0 ≤ h^3 by positivity]

end Bulk

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
