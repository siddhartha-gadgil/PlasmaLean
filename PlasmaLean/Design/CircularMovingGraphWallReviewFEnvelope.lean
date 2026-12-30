/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewFMass
public import PlasmaLean.Design.CircularMovingGraphWallReviewFDefect

/-! # A fixed dilated envelope for the Lipschitz defect -/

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

variable {L : ℝ≥0} {K : Space → ℝ} {b : Space → Space} {t : ℝ}

def weight (L : ℝ≥0) (K : Space → ℝ) (x : Space) :=
  K x * (‖Mollify.trace‖ * L) + ‖fderiv ℝ K x‖ * (L * ‖x‖)

theorem Profile.weighted (a : Profile K) (L : ℝ≥0) :
    Continuous (weight L K) ∧ HasCompactSupport (weight L K) ∧ ∀ x, 0 ≤ weight L K x := by
  refine ⟨(a.regular.continuous.mul continuous_const).add
      ((a.regular.continuous_fderiv (by simp)).norm.mul
      (continuous_const.mul continuous_norm)),?_,?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact a.compact.isCompact
    intro x hx
    by_contra n
    have e : x ∉ tsupport (fderiv ℝ K) := fun h => n (tsupport_fderiv_subset ℝ h)
    exact hx (by simp [weight,image_eq_zero_of_notMem_tsupport n,
      image_eq_zero_of_notMem_tsupport e])
  · intro x
    have := a.nonneg x
    unfold weight
    positivity

theorem Profile.dominates (a : Profile K) (l : LipschitzWith L b)
    (p : 0 < t) (x y : Space) :
    ‖defect (dilate t K) b x y‖ ≤ dilate t (weight L K) (x-y) := by
  let w := dilate t K
  have c : ContDiff ℝ 1 K := a.regular.of_le (by simp)
  have k : ‖b y-b x‖ ≤ L * ‖x-y‖ := by
    rw [norm_sub_rev]
    exact l.norm_sub_le _ _
  rw [defect,test_deriv (dilate_smooth t c)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Real.norm_of_nonneg (dilate_nonneg p a.nonneg _),norm_neg]
  have r := mul_le_mul_of_nonneg_left (div_bound l y) (dilate_nonneg p a.nonneg (x-y))
  refine (add_le_add r (((fderiv ℝ w (x-y)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left k (norm_nonneg _)))).trans_eq ?_
  unfold w
  rw [dilate_deriv p c]
  simp only [dilate,weight,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p)]
  ring

end Friedrichs
end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
