/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditHalfDirection

/-! # The explicit unweighted half estimate from directional prices -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.HalfAudit
open WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {f w r s : Label} {U V : Plane → Plane} {E M : ℝ}

structure Estimate (f : Label) (M : ℝ) : Prop where
  summable : Summable (fun k => halfWeight k * ‖loadCoeff f k‖^2)
  bound : halfCost (loadCoeff f) ≤ M

theorem Estimate.weaken (x : Estimate f M) (e : M ≤ E) : Estimate f E :=
  ⟨x.summable,x.bound.trans e⟩

def constant (B : ℝ) := 3 * (1 + directionPrice B + directionPrice B)

theorem constant_pos (B : ℝ) : 0 < constant B := by
  have p := direction_pos B
  unfold constant
  positivity

theorem c1_summable (c : ContDiff ℝ 1 w) (p : Periodic w) :
    Summable (fun k => halfWeight k * ‖loadCoeff w k‖^2) := by
  have e : ∀ S, cost S (loadCoeff w) ≤
      (mass w + mass (fun q => fderiv ℝ w q (1,0)) +
        mass (fun q => fderiv ℝ w q (0,1))) / (2*π)^2 := by
    intro S
    rw [le_div_iff₀ (by positivity),mul_comm]
    apply le_trans _ (first_bessel c p S)
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
      (by nlinarith [halfWeight_one k]) (sq_nonneg _)
  exact (total e).1

variable {A C B : ℝ}

theorem priced (h : Square f) (u : BoundedFrame U V B)
    (x : Price f U A) (y : Price f V C) (ac : A + C ≤ 10 * E) (p : 0 ≤ E) :
    Estimate f (constant B * (E + mass f)) := by
  let a := loadCoeff f
  have lower : 1 ≤ (2*π)^2 := by nlinarith [Real.pi_gt_three]
  have dir (g : FaceMode → ℤ) (d : Plane) (hd : ‖d‖ ≤ 1)
      (dx : ∀ S a q, fderiv ℝ (facePoly S a) q d =
        facePoly S (fun k => Complex.I * (g k : ℂ) * a k) q) (S : Finset FaceMode) :
      modeMass S (dualMode a g) ≤ directionPrice B * (E + mass f) := by
    have t := direction h u x y ac p hd S (dualMode a g)
    unfold RealPoly at t
    rw [dual h S g d (dx S),neg_sq,mul_pow] at t
    have z : 0 ≤ modeMass S (dualMode a g) := Finset.sum_nonneg
      fun j _ => mul_nonneg (zero_le_one.trans (Frequency.one_le j 0)) (sq_nonneg _)
    rcases z.eq_or_lt with zero|pos
    · rw [← zero]
      exact mul_nonneg (direction_pos _) (add_nonneg p (mass_nonneg _))
    apply le_of_mul_le_mul_right _ pos
    rw [← sq]
    exact (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ lower)).trans t
  have e (S : Finset FaceMode) : cost S a ≤ constant B * (E + mass f) := by
    have m : (∑ k ∈ S, ‖a k‖^2) ≤ E + mass f :=
      ((le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) lower).trans
        (bessel h S)).trans (le_add_of_nonneg_left p)
    have l := dir Prod.fst (1,0) (by simp [Prod.norm_def]) facePoly_fst S
    have r := dir Prod.snd (0,1) (by simp [Prod.norm_def]) facePoly_snd S
    refine le_trans ?_ (((split_mass S a).trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add m l) r) (by norm_num))).trans_eq ?_)
    · exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (weight_bound j) (sq_nonneg _)
    · unfold constant
      ring
  exact ⟨(total e).1,(total e).2⟩

theorem intrinsic (h : Square f) (u : BoundedFrame U V B)
    (x : Tests f U E) (y : Tests f V E) (p : 0 ≤ E) :
    Estimate f (constant B * (E + mass f)) :=
  priced h u (x.price h u.cu.continuous p) (y.price h u.cv.continuous p) (by linarith) p

end Persist.GraphMetric.HalfAudit
end PlasmaLean.Circular.Construction.Flow
