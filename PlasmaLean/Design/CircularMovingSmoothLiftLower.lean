/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSmoothLiftAngular

/-! # A square-function class for vector fields on a collar -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Filter Topology MeasureTheory Real Metric
open CoilControl CoilControl.Newton
open scoped ContDiff fwdDiff


open Frequency CurvedFace


namespace Frequency

/-- First-order flat derivatives and values. -/
def flatCost (F : BoxPoint → Space) (p : BoxPoint) :=
  ‖fderiv ℝ F p‖^2 + ‖F p‖^2

theorem flatCost_integrable {F : BoxPoint → Space} (cf : ContDiff ℝ 1 F) (r : ℝ) :
    IntegrableOn (flatCost F) (cellBand r) :=
  (((cf.continuous_fderiv one_ne_zero).norm.pow 2).add (cf.continuous.norm.pow 2)).continuousOn.integrableOn_compact
    (compact_cellBand r)

/-- Dyadically weighted summability in the first-order flat norm. -/
structure BoxSquare (n : ℕ) (r : ℝ) (U : ℕ → BoxPoint → Space) : Prop where
  regular : ∀ j, ContDiff ℝ 1 (U j)
  square : Summable (fun j : ℕ => ((2:ℝ)^j)^(2*n+1) * ∫ p in cellBand r, flatCost (U j) p)

variable {n : ℕ} {r : ℝ} {U V : ℕ → BoxPoint → Space}

private theorem square_bound {E : Type*} [NormedAddCommGroup E] (x y : E) :
    ‖x+y‖^2 ≤ 2 * (‖x‖^2 + ‖y‖^2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2).trans ?_
  nlinarith only [sq_nonneg (‖x‖ - ‖y‖)]

theorem BoxSquare.add (a : BoxSquare n r U) (b : BoxSquare n r V) :
    BoxSquare n r (U+V) := by
  have c (j) : ContDiff ℝ 1 ((U+V) j) := (a.regular j).add (b.regular j)
  refine ⟨c,((a.square.add b.square).mul_left 2).of_nonneg_of_le ?_ ?_⟩
  · exact fun _ => mul_nonneg (by positivity) (integral_nonneg fun _ => by unfold flatCost; positivity)
  intro j
  simp only [Pi.add_apply]
  rw [← mul_add,mul_left_comm 2,← integral_add (flatCost_integrable (a.regular j) r)
    (flatCost_integrable (b.regular j) r)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← integral_const_mul]
  apply integral_mono (flatCost_integrable (c j) _)
    (((flatCost_integrable (a.regular j) r).add (flatCost_integrable (b.regular j) r)).const_mul _)
  intro p
  simp only [flatCost,Pi.add_apply,fderiv_add ((a.regular j).differentiable one_ne_zero p)
    ((b.regular j).differentiable one_ne_zero p)]
  linear_combination square_bound (fderiv ℝ (U j) p) (fderiv ℝ (V j) p) +
    square_bound (U j p) (V j p)

private theorem lower_sum {a : FaceMode → ℂ}
    (ha : Summable (fun k => (R k 0 ^ (n+1) * ‖a k‖)^2)) {m : ℕ} (le : m ≤ n+1) :
    Summable (fun k => (R k 0 ^ m * ‖a k‖)^2) := by
  refine ha.of_nonneg_of_le (fun _ => sq_nonneg _) fun k => ?_
  have p := one_le k 0
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ p le) (norm_nonneg _)) _

/-- When a derivatives have fallen on a smooth multiplier, the remaining b
differences need only their own lower-order square function. -/
theorem lower_lift {β : ℝ → ℝ} (cb : ContDiff ℝ ∞ β) (kb : HasCompactSupport β)
    {c : FaceMode → ℂ} (hc : Summable (fun k => (R k 0 ^ (n+1) * ‖c k‖)^2))
    {e : Plane} (he : ∀ k, |angularRate k e| ≤ R k 0) (a b : ℕ) (eq : a+b=n+1) :
    let F := fun j => angularDifference (dampedSeries β c) e (dyStep j) b
    (∀ j, Integrable (cylinderFirst (F j))) ∧
    Summable (fun j : ℕ => ((2:ℝ)^j)^(2*n+1) *
      (dyStep j ^ a)^2 * (∫ t, cylinderFirst (F j) t)) := by
  cases b with
  | zero =>
    have heq (j) : angularDifference (dampedSeries β c) e (dyStep j) 0 = dampedSeries β c := by
      funext t q
      simp [angularDifference]
    have sm := lower_sum hc (m := 1) (by omega)
    have h : Summable (fun k => R k 0 * ‖c k‖^2) := by
      refine sm.of_nonneg_of_le (fun k => mul_nonneg (zero_le_one.trans (one_le _ _))
        (sq_nonneg _)) fun k => ?_
      rw [pow_one,mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le _ _) (by norm_num)) (sq_nonneg _)
    have p (j : ℕ) : ((2:ℝ)^j)^(2*n+1) * (dyStep j ^ a)^2 = (1/2:ℝ)^j := by
      rw [dyStep,← pow_mul ((2:ℝ)^j)⁻¹,show a*2 = 2*n+1+1 by omega,inv_pow,pow_succ _ (2*n+1),
        one_div,inv_pow]
      field_simp
    simp only [heq,p]
    exact ⟨fun _ => (collar_limit_bound cb kb h (fun t ht => damped_truncated kb c ht)).1,
      (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right _⟩
  | succ b =>
    have sm := lower_sum hc (m := b+1) (by omega)
    have p (j : ℕ) : ((2:ℝ)^j)^(2*n+1) * (dyStep j ^ a)^2 = ((2:ℝ)^j)^(2*b+1) := by
      rw [dyStep,← pow_mul ((2:ℝ)^j)⁻¹,show 2*n+1 = 2*b+1+a*2 by omega,inv_pow,pow_add]
      field_simp
    simp only [p]
    exact ⟨fun _ => (damped_difference_bound cb kb c e _ _ (phase_single sm _ _)).1,
      (damped_square cb kb c e he sm).1⟩

end Frequency
end PlasmaLean.Circular.Construction.Flow.Persist
