/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewGaussianSlice
public import PlasmaLean.Design.CircularMovingGraphWallReviewGaussianIntegrate

/-! # The finite Gaussian extension is bounded in the full first-order norm -/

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

def bill (a : FaceMode → ℂ) (k : FaceMode) := halfWeight k * ‖a k‖^2

theorem bill_nonneg (a : FaceMode → ℂ) (k : FaceMode) :
    0 ≤ bill a k := mul_nonneg (zero_le_one.trans (halfWeight_one k)) (sq_nonneg _)

variable {χ : ℝ → ℝ} {d : ℝ}

theorem Cut.flat (h : Cut χ d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (S : Finset FaceMode) (a : FaceMode → ℂ) (ρ : ℝ),
      (∫ z in cellBand ρ, boxFirst (sheet χ S a) z) ≤ M * ∑ k ∈ S, bill a k := by
  obtain ⟨K,pK,w⟩ := h.price
  refine ⟨(2*π)^2*K,by positivity,?_⟩
  intro S a ρ
  let f := fun k : FaceMode => fun t : ℝ => ‖a k‖^2 *
    volumeCost (window χ (halfWeight k)) (halfWeight k) t
  have ig (k : FaceMode) : Integrable (f k) := (w _ (halfWeight_one k)).1.const_mul _
  have e : cylinderFirst (sheet χ S a) = fun t => ∑ k ∈ S, f k t :=
    funext (h.slice S a)
  have c : ContDiff ℝ 1 (Function.uncurry (sheet χ S a)) :=
    (h.partial_smooth S a).of_le (by simp)
  have m : Integrable (cylinderFirst (sheet χ S a)) := by
    rw [e]
    exact integrable_finsetSum _ (fun k _ => ig k)
  refine (box_cylinder_le c m ρ).trans ?_
  rw [e,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [integral_finsetSum _ (fun k _ => ig k),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  unfold f
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (w _ (halfWeight_one k)).2 (sq_nonneg _)).trans_eq
    (by unfold bill; ring)

end HalfAudit.Gaussian
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
