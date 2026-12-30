/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewFHalf
public import PlasmaLean.Design.CircularMovingGraphWallReviewFScale

/-! # The mollified reflected field has vanishing normal component -/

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

namespace Friedrichs
open Metric Convolution
open scoped ENNReal NNReal

theorem flip_parity (u : Space → Space) :
    ∀ᵐ x : Space, flip u (mirror x) = mirror (flip u x) := by
  filter_upwards [off_plane] with x h
  rcases lt_or_gt_of_ne h with n|p
  · have r := flip_out (mirror_mem.mpr n) u
    rw [mirror_mirror] at r
    rw [flip_in (mirror_mem.mpr n),r,mirror_mirror]
  · rw [flip_out p,flip_in p]

theorem smooth_parity {K : Space → ℝ} (s : ∀ x, K (mirror x) = K x)
    (u : Space → Space) (x : Space) :
    smooth K (flip u) (mirror x) = mirror (smooth K (flip u) x) := by
  unfold smooth
  rw [← mirror.measurePreserving.integral_comp mirror_emb]
  refine Eq.trans (b := ∫ y, mirror.toContinuousLinearEquiv (K (x-y) • flip u y)) ?_
    (mirror.toContinuousLinearEquiv.integral_comp_comm _)
  apply integral_congr_ae
  filter_upwards [flip_parity u] with y h
  change _ = mirror _
  rw [← map_sub,s,h,map_smul]

theorem smooth_normal {K : Space → ℝ}
    (s : ∀ x y : Space, ‖x‖ = ‖y‖ → K x = K y) (u : Space → Space)
    (t : ℝ) {x : Space} (p : x 2 = 0) :
    smooth (dilate t K) (flip u) x 2 = 0 := by
  have a : ∀ y, dilate t K (mirror y) = dilate t K y := by
    intro y
    simp only [dilate]
    rw [← map_smul,s _ _ (mirror.norm_map _)]
  have h := congrArg (fun z : Space => z 2) (smooth_parity a u x)
  simp only [mirror_fixed p,mirror_axis] at h
  linarith

end Friedrichs
end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
