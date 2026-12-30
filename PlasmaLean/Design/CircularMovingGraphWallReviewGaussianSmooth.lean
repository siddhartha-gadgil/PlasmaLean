/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSmoothLiftJoint

public import PlasmaLean.Design.CircularMovingGraphWallReviewGaussianProfile

/-! # Joint smoothness of the full Gaussian Fourier series -/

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

def radial (k : FaceMode) : BoxPoint →L[ℝ] ℝ :=
  halfWeight k • ContinuousLinearMap.fst ℝ ℝ Plane

def angular : BoxPoint →L[ℝ] Plane := ContinuousLinearMap.snd ℝ ℝ Plane

def dampedWave (b : ℝ → ℝ) (k : FaceMode) (p : BoxPoint) :=
  b (radial k p) • faceWave k (angular p)

theorem dampedWave_smooth {b : ℝ → ℝ} (cb : ContDiff ℝ ∞ b) (k : FaceMode) :
    ContDiff ℝ ∞ (dampedWave b k) :=
  (cb.comp (radial k).contDiff).smul ((faceWave_smooth k).comp angular.contDiff)

theorem dampedWave_bound :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧ ∀ n k p,
      ‖iteratedFDeriv ℝ n (dampedWave gauss k) p‖ ≤ C n * R k 0 ^ n := by
  have cb := gauss_smooth
  choose A hA using gauss_decay
  have pa (i) : 0 ≤ A i := (norm_nonneg _).trans (hA i 0)
  refine ⟨fun n => ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * A i,
    fun n => Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (pa i),?_⟩
  intro n k p
  have r := zero_lt_one.trans_le (one_le k 0)
  have ar : ‖radial k‖ ≤ R k 0 := by
    have m := zero_le_one.trans (halfWeight_one k)
    rw [radial,norm_smul,Real.norm_of_nonneg m]
    exact (mul_le_of_le_one_right m (ContinuousLinearMap.norm_fst_le _ _ _)).trans
      (WallL2.weight_bound k)
  have fb (i) : ‖iteratedFDeriv ℝ i (gauss ∘ radial k) p‖ ≤ A i * R k 0 ^ i := by
    rw [(radial k).iteratedFDeriv_comp_right cb p (by simp)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact mul_le_mul (hA i _) (pow_le_pow_left₀ (norm_nonneg _) ar i)
      (by positivity) (pa i)
  have gb (i) : ‖iteratedFDeriv ℝ i (faceWave k ∘ angular) p‖ ≤ R k 0 ^ i := by
    rw [angular.iteratedFDeriv_comp_right (faceWave_smooth k (n := ∞)) p (by simp)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
      (ContinuousLinearMap.norm_snd_le _ _ _))).trans (faceWave_bound k i _)
  refine (norm_iteratedFDeriv_smul_le (cb.comp (radial k).contDiff)
    ((faceWave_smooth k).comp angular.contDiff) p (n := n) (by simp)).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have le := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (fb i) (by positivity)) (gb (n-i))
    (norm_nonneg _) (mul_nonneg (by positivity) (mul_nonneg (pa i) (by positivity)))).trans
  rw [mul_assoc,mul_assoc (A i),← pow_add,Nat.add_sub_of_le le,mul_assoc]

end HalfAudit.Gaussian
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
