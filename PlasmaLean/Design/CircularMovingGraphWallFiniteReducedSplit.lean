/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteReducedCount

/-! # Sharp power in the cubic estimate by frequency splitting -/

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

variable (S : Finset FaceMode) (f : Label)

private theorem low_bound {K : ℝ} (p : 1 ≤ K)
    (h : ∀ k ∈ S, R k 0 ≤ K) :
    (∑ k ∈ S, R k 0 * ‖loadCoeff f k‖)^2 ≤
      9*K^3 * modeMass S (loadCoeff f) := by
  have m := midpoint S
    (fun k => mul_nonneg (positive k).le (norm_nonneg (loadCoeff f k)))
    (fun k => (positive k).le)
    (fun k => mul_nonneg (positive k).le (sq_nonneg ‖loadCoeff f k‖))
    (fun _ => by ring)
  exact m.trans (mul_le_mul_of_nonneg_right (low_mass S p h)
    (Finset.sum_nonneg fun k _ => mul_nonneg (positive k).le (sq_nonneg _)))

private theorem high_bound {K : ℝ} (p : 1 ≤ K) :
    K^3 * (∑ k ∈ S with ¬R k 0 ≤ K, R k 0 * ‖loadCoeff f k‖) ≤
      ∑ k ∈ S, R k 0 ^ 4 * ‖loadCoeff f k‖ := by
  rw [Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset (fun k => ¬R k 0 ≤ K) S)
    (fun _ _ _ => summand_nonneg ..))
  refine Finset.sum_le_sum fun k hk => ?_
  have t := le_of_not_ge (Finset.mem_filter.mp hk).2
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans p) t 3)
    (mul_nonneg (positive k).le (norm_nonneg (loadCoeff f k)))).trans_eq (by ring)

theorem split_estimate {M : ℝ} (p : 0 ≤ M) (h : ∀ T, modeMass T (loadCoeff f) ≤ M) :
    (∑ k ∈ S, R k 0 * ‖loadCoeff f k‖)^3 ≤
      72 * (∑ k ∈ S, R k 0 ^ 4 * ‖loadCoeff f k‖) * M := by
  let a (k) := R k 0 * ‖loadCoeff f k‖
  let x := ∑ k ∈ S, a k
  let y := ∑ k ∈ S, R k 0 ^ 4 * ‖loadCoeff f k‖
  have px : 0 ≤ x := Finset.sum_nonneg fun k _ =>
    mul_nonneg (positive _).le (norm_nonneg _)
  have xy : x ≤ y := Finset.sum_le_sum fun k _ => by
    simpa only [pow_one] using summand_le (by norm_num : 1 ≤ 4) f k
  change x^3 ≤ 72*y*M
  rcases px.eq_or_lt with z|pos
  · have py := px.trans xy
    rw [←z,zero_pow (by decide)]
    positivity
  let K := (2*y/x) ^ ((↑(3:ℕ):ℝ)⁻¹)
  have q : 1 ≤ 2*y/x := (le_div_iff₀ pos).mpr (by linarith)
  have pk : 1 ≤ K := one_le_rpow q (by positivity)
  have eq : K^3*x = 2*y :=
    (congrArg (· * x) (rpow_inv_natCast_pow (zero_le_one.trans q)
      (by decide : (3:ℕ) ≠ 0))).trans (div_mul_cancel₀ _ pos.ne')
  let T := S.filter (fun k => R k 0 ≤ K)
  have big : K^3 * (x - ∑ k ∈ T, a k) ≤ y := by
    have e := Finset.sum_filter_add_sum_filter_not S (fun k => R k 0 ≤ K) a
    rw [show x - ∑ k ∈ T, a k = _ from sub_eq_of_eq_add' e.symm]
    exact high_bound S f pk
  rw [mul_sub,eq] at big
  have low : x ≤ 2*∑ k ∈ T, a k := by
    apply (mul_le_mul_iff_right₀ (pow_pos (zero_lt_one.trans_le pk) 3)).mp
    linarith only [big,eq]
  have b := (low_bound T f pk (fun _ hk => (Finset.mem_filter.mp hk).2)).trans
    (mul_le_mul_of_nonneg_left (h T) (by have := zero_lt_one.trans_le pk; positivity))
  have c := pow_le_pow_left₀ px low 2
  change (∑ k ∈ T, a k)^2 ≤ _ at b
  have d : x^2 ≤ 36*K^3*M := by linarith only [c,b]
  linarith only [mul_le_mul_of_nonneg_right d px,congrArg (· * M) eq]

end Reduced
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
