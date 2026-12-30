/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewGaussianTail

/-! # Differences of Gaussian collar extensions -/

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

variable {a b : FaceMode → ℂ}

theorem rapid.sub (ha : rapid a) (hb : rapid b) : rapid (a-b) := by
  intro n
  apply ((ha n).add (hb n)).of_nonneg_of_le
  · intro k
    have p := Frequency.one_le k 0
    positivity
  intro k
  rw [Pi.sub_apply,← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _)
    (pow_nonneg (zero_le_one.trans (Frequency.one_le _ _)) _)

theorem extend_sub (ha : rapid a) (hb : rapid b) (i : CurvedFace) (d : ℝ)
    (χ : ℝ → ℝ) : extend i d χ (a-b) = extend i d χ a - extend i d χ b := by
  have r (p : BoxPoint) : raw (a-b) p = raw a p - raw b p := by
    refine HasSum.unique ((ha.sub hb).sum p) ?_
    simpa only [mode,Pi.sub_apply,Pi.smul_apply,sub_smul] using (ha.sum p).sub (hb.sum p)
  funext x
  unfold extend transplant
  rw [Pi.sub_apply]
  split
  · simp only [collar,r,Complex.sub_re,mul_sub]
  exact (sub_zero _).symm

end HalfAudit.Gaussian
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
