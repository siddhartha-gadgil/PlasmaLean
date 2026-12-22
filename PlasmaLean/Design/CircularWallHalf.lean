/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallDual
public import PlasmaLean.Design.CircularWallLow

/-! # From negative half derivative tests to the positive half norm -/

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

def halfWeight (k : ℤ × ℤ) := √(1+(k.1:ℝ)^2+(k.2:ℝ)^2)

theorem halfWeight_one (k) : 1 ≤ halfWeight k := by
  unfold halfWeight
  exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (k.1:ℝ),sq_nonneg (k.2:ℝ)])

def ModeTests (f : ℤ × ℤ → ℂ) (B : ℝ) :=
  ∀ (S : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ),
    ‖∑ k ∈ S, f k * a k‖^2 ≤ B * ∑ k ∈ S, halfWeight k * ‖a k‖^2

theorem half_control {f : ℤ × ℤ → ℂ} {B : ℝ} (p : 0 ≤ B)
    (x : ModeTests (fun k => k.1 * f k) B) (y : ModeTests (fun k => k.2 * f k) B)
    (S : Finset (ℤ × ℤ)) :
    ∑ k ∈ S, halfWeight k * ‖f k‖^2 ≤ (∑ k ∈ S, ‖f k‖^2) + 2*B := by
  have pw (k) := zero_lt_one.trans_le (halfWeight_one k)
  have a := half_dual S _ halfWeight pw B p (x S)
  have b := half_dual S _ halfWeight pw B p (y S)
  rw [two_mul]
  apply le_trans _ (add_le_add_right (add_le_add a b) _)
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  simp only [mode_cost]
  have sq : halfWeight k ^ 2 = 1+(k.1:ℝ)^2+(k.2:ℝ)^2 := Real.sq_sqrt (by positivity)
  have := pw k
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr (halfWeight_one k)) (sq_nonneg ‖f k‖),
    congrArg (fun t : ℝ => t * ‖f k‖^2) sq]

end Persist

end PlasmaLean.Circular.Construction.Flow
