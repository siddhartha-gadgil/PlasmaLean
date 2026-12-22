/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallDecay

/-! # Finite Fourier energy of the decaying cylinder extension -/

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

abbrev FaceMode := ℤ × ℤ

def damp (a : FaceMode → ℂ) (r : ℝ) (k : FaceMode) :=
  (Real.exp (-halfWeight k * r) : ℂ) * a k

theorem damp_norm (a : FaceMode → ℂ) (r : ℝ) (k : FaceMode) :
    ‖damp a r k‖^2 = Real.exp (-2*halfWeight k*r) * ‖a k‖^2 := by
  rw [damp,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,sq,← Real.exp_add]
  ring_nf

theorem damp_deriv (a : FaceMode → ℂ) (r : ℝ) (k : FaceMode) :
    HasDerivAt (fun t => damp a t k) (-(halfWeight k:ℂ) * damp a r k) r := by
  have d := (((hasDerivAt_id' r).const_mul (-halfWeight k)).exp.ofReal_comp).mul_const (a k)
  unfold damp
  convert d using 1
  push_cast
  ring

def faceBudget (S : Finset FaceMode) (a : FaceMode → ℂ) :=
  ∑ k ∈ S, halfWeight k * ‖a k‖^2

def sliceBudget (S : Finset FaceMode) (a : FaceMode → ℂ) (r : ℝ) :=
  ∑ k ∈ S, (halfWeight k)^2 * ‖damp a r k‖^2

theorem slice_bound (S : Finset FaceMode) (a : FaceMode → ℂ) {h : ℝ} (ph : 0 < h) :
    sliceBudget S a h ≤ (1/h)*faceBudget S a := by
  unfold sliceBudget faceBudget
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [damp_norm,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (wall_leak _ _ ph (zero_lt_one.trans_le (halfWeight_one k)))
    (sq_nonneg _)

theorem cylinder_bound (S : Finset FaceMode) (a : FaceMode → ℂ) {h : ℝ} (ph : 0 ≤ h) :
    (∫ r in (0:ℝ)..h, 2 * sliceBudget S a r) ≤ faceBudget S a := by
  simp only [sliceBudget,damp_norm,Finset.mul_sum,← mul_assoc]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_le_sum
    intro k _
    rw [intervalIntegral.integral_mul_const]
    exact mul_le_mul_of_nonneg_right (wall_decay _ _ ph (zero_lt_one.trans_le (halfWeight_one k)))
      (sq_nonneg _)
  · intro k _
    apply Continuous.intervalIntegrable
    fun_prop

end Persist

end PlasmaLean.Circular.Construction.Flow
