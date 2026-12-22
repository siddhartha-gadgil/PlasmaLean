/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallHalf

/-! # Separating a fixed finite mode set in the half-norm estimate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

theorem finite_cut (R : ℝ) :
    ∃ S : Finset (ℤ × ℤ), ∀ k ∉ S, R ≤ halfWeight k := by
  obtain ⟨n,hn⟩ := exists_nat_gt R
  let I := Finset.Icc (-(n:ℤ)) (n:ℤ)
  refine ⟨I ×ˢ I,?_⟩
  intro k h
  by_contra! e
  have a := e.trans hn
  have eq : halfWeight k ^ 2 = 1+(k.1:ℝ)^2+(k.2:ℝ)^2 := Real.sq_sqrt (by positivity)
  have b := pow_lt_pow_left₀ a (zero_le_one.trans (halfWeight_one k)) (by norm_num : (2:ℕ) ≠ 0)
  apply h
  simp only [I,Finset.mem_product,Finset.mem_Icc]
  have p : 0 ≤ (n:ℝ) := by positivity
  have x : (k.1:ℝ)^2 < (n:ℝ)^2 := by nlinarith [sq_nonneg (k.2:ℝ)]
  have y : (k.2:ℝ)^2 < (n:ℝ)^2 := by nlinarith [sq_nonneg (k.1:ℝ)]
  have l {z : ℤ} (hz : (z:ℝ)^2 < (n:ℝ)^2) : -(n:ℤ) ≤ z ∧ z ≤ (n:ℤ) := by
    have r : -(n:ℝ) ≤ (z:ℝ) ∧ (z:ℝ) ≤ n := by constructor <;> nlinarith
    exact_mod_cast r
  exact ⟨l x,l y⟩

theorem cut_bound {f : ℤ × ℤ → ℂ} {B D R : ℝ} (pr : 0 < R) (pb : 0 ≤ B)
    (d : HasSum (fun k => ‖f k‖^2) D)
    (x : ModeTests (fun k => k.1 * f k) B) (y : ModeTests (fun k => k.2 * f k) B)
    {S : Finset (ℤ × ℤ)} (cut : ∀ k ∉ S, R ≤ halfWeight k) :
    R*D ≤ D + 2*B + R * ∑ k ∈ S, ‖f k‖^2 := by
  apply le_of_tendsto (d.const_mul R)
  filter_upwards with T
  have u := half_control pb x y T
  have v := d.summable.sum_le_tsum T (fun i _ => sq_nonneg _) |>.trans_eq d.tsum_eq
  have w := Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_right (s₁ := T) (s₂ := S))
    (f := fun k => ‖f k‖^2) (fun i _ _ => sq_nonneg _)
  apply le_trans _ (add_le_add (u.trans (by gcongr)) (mul_le_mul_of_nonneg_left w pr.le))
  rw [show T ∩ S = T.filter (· ∈ S) by ext; simp]
  simp only [Finset.mul_sum,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  split
  · have := halfWeight_one k
    exact le_add_of_nonneg_left (mul_nonneg (zero_le_one.trans this) (sq_nonneg _))
  · simp only [mul_zero,add_zero]
    exact mul_le_mul_of_nonneg_right (cut _ ‹_›) (sq_nonneg _)

end Persist

end PlasmaLean.Circular.Construction.Flow
