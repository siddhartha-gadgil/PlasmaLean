/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewGaussianTrace
public import PlasmaLean.Design.CircularMovingGraphWallReviewGaussianClip

/-! # The full cylinder estimate for rapidly decaying Fourier coefficients -/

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

variable {χ : ℝ → ℝ} {d : ℝ}

theorem rapid.cost {a : FaceMode → ℂ} (h : rapid a) : Summable (bill a) := by
  let M := ∑' k, ‖a k‖
  have u := h 0
  simp only [pow_zero,one_mul] at u
  refine ((h 1).mul_right M).of_nonneg_of_le (bill_nonneg a) ?_
  intro k
  rw [bill,pow_one,pow_two,← mul_assoc]
  have v : ‖a k‖ ≤ M := u.le_tsum k (fun _ _ => norm_nonneg _)
  exact mul_le_mul (mul_le_mul_of_nonneg_right (WallL2.weight_bound k) (norm_nonneg _))
    v (norm_nonneg _) (mul_nonneg (zero_le_one.trans (Frequency.one_le _ _)) (norm_nonneg _))

theorem Cut.total (h : Cut χ d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (a : FaceMode → ℂ), rapid a → ∀ ρ : ℝ,
      (∫ z in cellBand ρ, boxFirst (Function.curry (pad χ (raw a))) z) ≤
        M * halfCost a := by
  obtain ⟨M,p,hM⟩ := h.flat
  refine ⟨M,p,?_⟩
  intro a m ρ
  have c : ContDiff ℝ 1 (Function.uncurry (Function.curry (pad χ (raw a)))) :=
    ((h.regular.comp contDiff_fst).smul m.smooth).of_le (by simp)
  refine integral_limit (g := fun S => boxFirst (sheet χ S a)) (compact_cellBand _)
    (boxFirst_continuous c)
    (fun S => boxFirst_continuous ((h.partial_smooth S a).of_le (by simp)))
    (fun S x => by unfold boxFirst; positivity) (m.first h) ?_
  intro S
  exact (hM S a ρ).trans (mul_le_mul_of_nonneg_left
    (m.cost.sum_le_tsum S (fun k _ => bill_nonneg a k)) p)

end HalfAudit.Gaussian
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
