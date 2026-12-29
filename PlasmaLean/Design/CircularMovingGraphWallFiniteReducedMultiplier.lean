/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteReducedProduct

/-! # Bounded multiplication on the trace space -/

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

variable {a w : Label} {M : ℝ}

private theorem shift (k j : FaceMode) : R k 0 ≤ 2 * R j 0 * R (k-j) 0 := by
  have h := (le_abs_self _).trans (diff_le k j)
  rw [show R k j = R (k-j) 0 by simp [R]] at h
  nlinarith [one_le j 0,one_le (k-j) 0]

private theorem transfer (S : Finset FaceMode) (j : FaceMode)
    (h : ∀ T, modeMass T (loadCoeff w) ≤ M) :
    (∑ k ∈ S, R k 0 * ‖loadCoeff w (k-j)‖^2) ≤ 2 * R j 0 * M := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h (S.image fun k => k-j))
    (mul_nonneg (by norm_num) (positive j).le))
  rw [modeMass,Finset.sum_image sub_left_injective.injOn,Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => (mul_le_mul_of_nonneg_right (shift k j)
    (sq_nonneg ‖loadCoeff w (k-j)‖)).trans_eq (by ring)

private theorem weighted (T : Finset FaceMode) (k : FaceMode) (u : FiniteLift.Regular a) (w : Label) :
    ‖∑ j ∈ T, loadCoeff a j * loadCoeff w (k-j)‖^2 ≤
      size 1 a * (∑ j ∈ T, ‖loadCoeff a j‖ * ‖loadCoeff w (k-j)‖^2) := by
  have b : ∑ j ∈ T, ‖loadCoeff a j‖ ≤ size 1 a := by
    apply le_trans _ ((u.summable (by norm_num : 1 ≤ 7)).sum_le_tsum T
      (fun _ _ => summand_nonneg ..))
    apply Finset.sum_le_sum
    intro j _
    rw [pow_one]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le j 0)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  exact (midpoint T
    (fun j => mul_nonneg (norm_nonneg (loadCoeff a j)) (norm_nonneg (loadCoeff w (k-j))))
    (fun j => norm_nonneg (loadCoeff a j))
    (fun j => mul_nonneg (norm_nonneg (loadCoeff a j)) (sq_nonneg ‖loadCoeff w (k-j)‖))
    (fun _ => by ring)).trans (mul_le_mul_of_nonneg_right b
      (Finset.sum_nonneg fun _ _ => by positivity))

theorem multiplier (S : Finset FaceMode) (u : FiniteLift.Regular a) (c : Continuous w)
    {B : ℝ} (b : ∀ q, ‖w q‖ ≤ B)
    (p : 0 ≤ M) (h : ∀ T, modeMass T (loadCoeff w) ≤ M) :
    modeMass S (loadCoeff (a*w)) ≤ 2 * size 1 a ^ 2 * M := by
  unfold modeMass
  apply le_of_tendsto (tendsto_finsetSum S (fun k _ =>
    (tendsto_const_nhds (x:=R k 0)).mul (((product_coeff u c b k).norm).pow 2)))
  filter_upwards with T
  let x := fun k j => ‖loadCoeff a j‖ * (R k 0 * ‖loadCoeff w (k-j)‖^2)
  have first (k) : R k 0 * ‖∑ j ∈ T, loadCoeff a j * loadCoeff w (k-j)‖^2 ≤
      size 1 a * ∑ j ∈ T, x k j := by
    refine (mul_le_mul_of_nonneg_left (weighted T k u w) (positive k).le).trans_eq ?_
    rw [mul_left_comm,Finset.mul_sum]
    exact congrArg (size 1 a * ·) (Finset.sum_congr rfl (fun _ _ => by unfold x; ring))
  refine (Finset.sum_le_sum (fun k _ => first k)).trans ?_
  rw [←Finset.mul_sum,Finset.sum_comm]
  have last (j) : ∑ k ∈ S, x k j ≤ R j 0 ^ 1 * ‖loadCoeff a j‖ * (2*M) := by
    unfold x
    rw [←Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (transfer S j h) (norm_nonneg _)).trans_eq (by ring)
  have d := (u.summable (by norm_num : 1 ≤ 7)).sum_le_tsum T (fun _ _ => summand_nonneg ..)
  have z := Finset.sum_le_sum (s:=T) (fun j _ => last j)
  rw [←Finset.sum_mul] at z
  exact (mul_le_mul_of_nonneg_left (z.trans (mul_le_mul_of_nonneg_right d (by positivity)))
    (size_nonneg 1 a)).trans_eq (by unfold FiniteLift.size; ring)

end Reduced
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
