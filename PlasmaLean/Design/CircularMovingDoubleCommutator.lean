/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGalerkinEquilibrium

/-! # The finite-mode double commutator estimate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology
open Finset


variable {ι : Type*} [Fintype ι]

def modePair (A : ι → ι → ℝ) (x y : ι → ℝ) := ∑ k, ∑ l, A k l * x k * y l

/-- Symmetry turns two derivatives on one argument into one derivative on
each argument, with a remainder involving only the difference of weights. -/
theorem double_commutator (A : ι → ι → ℝ) (symm : ∀ k l, A k l = A l k) (d z : ι → ℝ) :
    modePair A (d*z) (d*z) - modePair A (d^2*z) z =
      -(1/2 : ℝ) * ∑ k, ∑ l, A k l * (d k - d l)^2 * z k * z l := by
  have rev : modePair A (d^2*z) z = modePair A z (d^2*z) := by
    unfold modePair
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro l _
    rw [symm l k]
    ring
  have avg : modePair A (d^2*z) z =
      (1/2 : ℝ) * (modePair A (d^2*z) z + modePair A z (d^2*z)) := by
    rw [rev]
    ring
  rw [avg]
  unfold modePair
  simp only [← sum_add_distrib,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  simp only [Pi.mul_apply,Pi.pow_apply]
  ring

/-- The symmetric Schur estimate uses only the row sums. -/
theorem mode_schur (R : ι → ι → ℝ) (symm : ∀ k l, R k l = R l k)
    (pos : ∀ k l, 0 ≤ R k l) {C : ℝ} (row : ∀ k, ∑ l, R k l ≤ C) (x : ι → ℝ) :
    modePair R x x ≤ C * ∑ k, x k ^ 2 := by
  have a : (∑ k, ∑ l, R k l * x k ^ 2) ≤ C * ∑ k, x k ^ 2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro k _
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (row k) (sq_nonneg _)
  have b : (∑ k, ∑ l, R k l * x l ^ 2) ≤ C * ∑ k, x k ^ 2 := by
    rw [sum_comm]
    refine le_trans (le_of_eq ?_) a
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro l _
    rw [symm l k]
  suffices 2 * modePair R x x ≤ (∑ k, ∑ l, R k l * x k ^ 2) +
      (∑ k, ∑ l, R k l * x l ^ 2) by linarith
  unfold modePair
  simp only [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro k _
  apply sum_le_sum
  intro l _
  nlinarith only [mul_nonneg (pos k l) (sq_nonneg (x k - x l))]

theorem double_commutator_bound (A : ι → ι → ℝ) (symm : ∀ k l, A k l = A l k)
    (d z w : ι → ℝ) (pos : ∀ k, 0 < w k) {C : ℝ}
    (row : ∀ k, (∑ l, |A k l| * (d k - d l)^2 / (w k * w l)) ≤ C) :
    |modePair A (d*z) (d*z) - modePair A (d^2*z) z| ≤ C/2 * ∑ k, (w k*z k)^2 := by
  let R := fun k l => |A k l| * (d k - d l)^2 / (w k * w l)
  have h (k l) : R k l = R l k := by
    unfold R
    rw [symm k l,sub_sq_comm,mul_comm (w k)]
  have r (k l) : 0 ≤ R k l := by
    exact div_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (mul_pos (pos k) (pos l)).le
  let x := fun k => |w k * z k|
  have e (k l) : |A k l * (d k - d l)^2 * z k * z l| = R k l * x k * x l := by
    simp only [R,x,abs_mul,abs_of_pos (pos k),abs_of_pos (pos l),abs_of_nonneg (sq_nonneg (d k - d l))]
    have pk := pos k
    have pl := pos l
    field_simp
  have bound : |∑ k, ∑ l, A k l * (d k - d l)^2 * z k * z l| ≤ modePair R x x := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply sum_le_sum
    intro k _
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp only [e,le_refl]
  rw [double_commutator A symm,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  refine (mul_le_mul_of_nonneg_left (bound.trans (mode_schur R h r row x)) (by norm_num)).trans ?_
  simp only [x,sq_abs]
  exact le_of_eq (by ring)

end PlasmaLean.Circular.Construction.Flow.Persist
