/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationGauge
public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationStep

/-! # Uniform first-order estimates on chords through the reference sheet -/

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

namespace Travel
variable {V : Space → Space} {Φ : Space ≃ₜ Space} {A : Space → ℝ} {K L t : ℝ}

theorem Gauge.pos (a : Gauge b A L d) : 0 < L := zero_lt_one.trans_le a.one

theorem Gauge.base (a : Gauge b A L d) (p : Plane) :
    A =ᶠ[𝓝 (movedPoint Ψ i p)] distOut b := by
  have e := a.small
  exact (a.agree p _ (by rw [sub_self,norm_zero]; positivity)).2

theorem norm_line (h : RegularMove Ψ) (i : CurvedFace) (r : ℝ) (p : Plane) :
    ‖line Ψ i (r,p) - movedPoint Ψ i p‖ = |r| := by
  rw [line,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,length h,mul_one]

theorem Gauge.line_value (a : Gauge b A L d) (m : |r| ≤ d) (p : Plane) :
    A (line Ψ i (r,p)) = r :=
  ((a.agree p _ (by rw [norm_line a.reg]; linarith only [m,a.small])).2.self_of_nhds).trans
    (coord_unique b (m.trans a.inside.le) p).1

theorem Gauge.affine (a : Gauge b A L d) {x y : Space} (p : Plane) {t : ℝ}
    (u : ‖x - movedPoint Ψ i p‖ ≤ t) (v : ‖y - movedPoint Ψ i p‖ ≤ t) :
    |A y - A x - ⟪y-x,outward Ψ i p⟫| ≤ L * t * ‖y-x‖ := by
  let z := movedPoint Ψ i p
  let T := fderiv ℝ A z
  have e : T (y-x) = ⟪y-x,outward Ψ i p⟫ := by
    unfold T z
    rw [(a.base p).fderiv_eq,dist_deriv b a.reg]
  have q (w : Space) (_ : w ∈ closedBall z t) :
      HasFDerivWithinAt (fun w => A w - T w)
        (fderiv ℝ A w - T) (closedBall z t) w :=
    ((a.c.differentiable (by norm_num) w).hasFDerivAt.sub T.hasFDerivAt).hasFDerivWithinAt
  have n (w : Space) (hw : w ∈ closedBall z t) : ‖fderiv ℝ A w - T‖ ≤ L*t :=
    (a.slope w z).trans (mul_le_mul_of_nonneg_left
      (by rw [← dist_eq_norm]; exact mem_closedBall.mp hw) a.pos.le)
  have m := (convex_closedBall z t).norm_image_sub_le_of_norm_hasFDerivWithin_le
    q n (x := x) (y := y)
    (mem_closedBall.mpr (by rw [dist_eq_norm]; exact u))
    (mem_closedBall.mpr (by rw [dist_eq_norm]; exact v))
  rw [← e,map_sub,← Real.norm_eq_abs,
    show A y - A x - (T y - T x) = A y - T y - (A x - T x) by abel]
  exact m

end Travel

end Geometry

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
