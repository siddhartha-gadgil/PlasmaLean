/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularSmoothing
public import PlasmaLean.Design.CircularMeanBounds

/-! # The normalized Dirichlet smoothing kernel -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.CircleEquation
open Real MeasureTheory

theorem cos_mode_integral (i : ℕ) :
    (∫ t in (0:ℝ)..2*π, 2*cos (((i:ℝ)+1)*t)) = 0 := by
  rw [intervalIntegral.integral_const_mul]
  have he := mode_integral (i+1) (Nat.succ_pos i) 1
  simp only [one_mul,wave,Complex.exp_re,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,
    sub_zero,mul_one,add_zero,Real.exp_zero,Nat.cast_add_one] at he
  rw [he,mul_zero]

/-- Convolution with this signed kernel retains frequencies through N. -/
def dirichlet (N : ℕ) : Kernel where
  k t := (1 + ∑ i ∈ Finset.range N, 2*cos (((i:ℝ)+1)*t))/(2*π)
  cont := by fun_prop
  mass := by
    let g := fun (i : ℕ) (t : ℝ) => 2*cos (((i:ℝ)+1)*t)
    have c (i : ℕ) : Continuous (g i) := by unfold g; fun_prop
    have cs : Continuous (fun t => ∑ i ∈ Finset.range N, g i t) := by fun_prop
    rw [intervalIntegral.integral_div,intervalIntegral.integral_add intervalIntegrable_const
      (cs.intervalIntegrable ..),intervalIntegral.integral_finsetSum
      (fun i _ => (c i).intervalIntegrable ..)]
    simp only [g,cos_mode_integral,Finset.sum_const_zero,add_zero,intervalIntegral.integral_const,
      sub_zero,smul_eq_mul,mul_one,div_self two_pi_pos.ne']

theorem dirichlet_bound (N : ℕ) (t : ℝ) :
    |(dirichlet N).k t| ≤ (1+2*N)/(2*π) := by
  dsimp [dirichlet]
  rw [abs_div,abs_of_pos two_pi_pos]
  apply div_le_div_of_nonneg_right _ two_pi_pos.le
  refine (abs_add_le _ _).trans ?_
  rw [abs_one]
  apply add_le_add le_rfl
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have b (i : ℕ) : |2*cos (((i:ℝ)+1)*t)| ≤ 2 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_of_le_one_right (by norm_num) (abs_cos_le_one _)
  exact (Finset.sum_le_sum (s := Finset.range N) (fun i _ => b i)).trans
    (by simp [mul_comm])

theorem dirichlet_smooth (N : ℕ) (n : WithTop ℕ∞) : ContDiff ℝ n (dirichlet N).k := by
  dsimp [dirichlet]
  fun_prop

theorem dirichlet_period (N : ℕ) : Function.Periodic (dirichlet N).k (2*π) := by
  intro t
  dsimp [dirichlet]
  have h (i : ℕ) : cos (((i:ℝ)+1)*(t+2*π)) = cos (((i:ℝ)+1)*t) := by
    rw [mul_add,← Nat.cast_add_one,cos_add_nat_mul_two_pi]
  simp_rw [h]

end PlasmaLean.Circular.Construction.Flow.CircleEquation
