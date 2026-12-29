/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteReducedSlope

/-! # A fourth-order tail above one frequency cutoff -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Reduced

open Material WallVacuum FiniteLift

variable {f g : Label} {K : ℝ}

def above (K : ℝ) (f : Label) (k : FaceMode) :=
  if R k 0 ≤ K then 0 else R k 0 ^ 4 * ‖loadCoeff f k‖

def tail (K : ℝ) (f : Label) := ∑' k, above K f k

theorem summable (c : FiniteLift.Regular f) (K : ℝ) : Summable (above K f) := by
  apply Summable.of_nonneg_of_le _ _ (c.summable (by norm_num : 4 ≤ 7))
  · intro k
    unfold above
    split
    · exact le_rfl
    exact summand_nonneg ..
  intro k
  unfold above
  split
  · exact summand_nonneg ..
  exact le_rfl

theorem split (c : FiniteLift.Regular f) (p : 0 < K) :
    size 4 f ≤ K^3 * size 1 f + tail K f := by
  have h := (c.summable (by norm_num : 1 ≤ 7)).mul_left (K^3)
  unfold FiniteLift.size tail
  rw [← tsum_mul_left,←h.tsum_add (summable c K)]
  refine (c.summable (by norm_num : 4 ≤ 7)).tsum_le_tsum ?_ (h.add (summable c K))
  intro k
  unfold above
  split
  · rename_i t
    rw [add_zero]
    exact (show _ = R k 0 ^ 3 * (R k 0 ^ 1 * ‖loadCoeff f k‖) by ring).trans_le
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (positive k).le t 3)
        (summand_nonneg 1 f k))
  exact le_add_of_nonneg_left (mul_nonneg (pow_nonneg p.le 3) (summand_nonneg ..))

def Moment (w : FaceMode → ℝ) (B : ℝ) (f : Label) :=
  Summable (fun k => w k * (R k 0 ^ 4 * ‖loadCoeff f k‖)) ∧
    (∑' k, w k * (R k 0 ^ 4 * ‖loadCoeff f k‖)) ≤ B

theorem weighted {w : FaceMode → ℝ} (n : ∀ k, 0 ≤ w k) {B a : ℝ} (p : Moment w B f)
    (c : FiniteLift.Regular f) (large : ∀ k, K < R k 0 → a ≤ w k) :
    a * tail K f ≤ B := by
  rw [tail,←tsum_mul_left]
  refine le_trans (((summable c K).mul_left a).tsum_le_tsum ?_ p.1) p.2
  intro k
  unfold above
  split
  · rw [mul_zero]
    exact mul_nonneg (n k) (summand_nonneg ..)
  · rename_i t
    exact mul_le_mul_of_nonneg_right (large k (lt_of_not_ge t)) (summand_nonneg ..)

theorem fifth (c : FiniteLift.Regular f) (K : ℝ) : K * tail K f ≤ size 5 f := by
  apply weighted (w := fun k => R k 0) (fun k => (positive k).le) _ c (fun _ h => h.le)
  have e (k) : R k 0 * (R k 0 ^ 4 * ‖loadCoeff f k‖) = R k 0 ^ 5 * ‖loadCoeff f k‖ := by ring
  unfold Moment
  simp only [e]
  exact ⟨c.summable (by norm_num),le_rfl⟩

end Reduced
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
