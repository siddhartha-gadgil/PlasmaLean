/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularKernelRegular
public import PlasmaLean.Design.CircularDirichlet
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! # Uniform derivative estimates for the Dirichlet truncation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.CircleEquation
open Real MeasureTheory

private def mode (j i : ℕ) (x : ℝ) :=
  2*((i:ℝ)+1)^j * cos (((i:ℝ)+1)*x - j*(π/2))

private def kernel (N j : ℕ) (x : ℝ) :=
  ((0:ℝ)^j + ∑ i ∈ Finset.range N, mode j i x) / (2*π)

private theorem mode_deriv (j i : ℕ) (x : ℝ) :
    HasDerivAt (mode j i) (-mode (j+1) i x) x := by
  have h := (((hasDerivAt_id' x).const_mul ((i:ℝ)+1)).sub_const (j*(π/2))).cos
  convert h.const_mul (2*((i:ℝ)+1)^j) using 1
  · rfl
  unfold mode
  rw [Nat.cast_add_one,add_mul (j:ℝ) 1,one_mul,← sub_sub,cos_sub_pi_div_two,pow_succ]
  ring

private theorem kernel_deriv (N j : ℕ) (x : ℝ) :
    HasDerivAt (kernel N j) (-kernel N (j+1) x) x := by
  have h := HasDerivAt.fun_sum (u := Finset.range N) (fun i _ => mode_deriv j i x)
  convert (h.const_add ((0:ℝ)^j)).div_const (2*π) using 1
  · rfl
  simp [kernel,Finset.sum_neg_distrib,neg_div]

private theorem kernel_bound (N j : ℕ) (x : ℝ) :
    |kernel N j x| ≤ 3*((N:ℝ)+1)^(j+1)/(2*π) := by
  have b (i : ℕ) (hi : i ∈ Finset.range N) : |mode j i x| ≤ 2*((N:ℝ)+1)^j := by
    rw [mode,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*((i:ℝ)+1)^j)]
    refine (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans ?_
    gcongr
    exact (Finset.mem_range.mp hi).le
  rw [kernel,abs_div,abs_of_pos two_pi_pos]
  apply div_le_div_of_nonneg_right _ two_pi_pos.le
  refine (abs_add_le _ _).trans ((add_le_add le_rfl
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum b))).trans ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,pow_succ,abs_of_nonneg (by positivity)]
  have h : (0:ℝ)^j ≤ ((N:ℝ)+1)^j := by gcongr; positivity
  linarith [show 0 ≤ ((N:ℝ)+1)^j by positivity,show 0 ≤ (N:ℝ)*((N:ℝ)+1)^j by positivity]

private theorem cut_formula (N j : ℕ) {f : ℝ → Plane} (cf : Continuous f)
    (pf : Function.Periodic f (2*π)) :
    iteratedDeriv j ((dirichlet N).apply f) =
    fun x => ∫ t in (0:ℝ)..2*π, kernel N j (t-x) • f t := by
  induction j with
  | zero =>
    rw [iteratedDeriv_zero]
    funext x
    let F := fun t => (dirichlet N).k (t-x) • f t
    have per : Function.Periodic F (2*π) := by
      intro t
      unfold F
      rw [add_sub_right_comm,dirichlet_period N _,pf _]
    have hv := intervalIntegral.integral_comp_add_left (a := 0) (b := 2*π) F x
    rw [add_zero,per.intervalIntegral_add_eq _ 0,zero_add] at hv
    simpa [F,Kernel.apply,dirichlet,kernel,mode] using hv
  | succ j ih =>
    rw [iteratedDeriv_succ,ih]
    have d : deriv (kernel N j) = fun t => -kernel N (j+1) t :=
      funext fun t => (kernel_deriv N j t).deriv
    have c : Continuous (deriv (kernel N j)) := by
      rw [d]
      unfold kernel mode
      fun_prop
    funext x
    rw [(translated_deriv cf (fun y => (kernel_deriv N j y).differentiableAt) c x).deriv]
    simp only [d,neg_neg]

/-- Moving the translation onto the kernel bounds every derivative
without imposing differentiability on the periodic input. -/
theorem cut_derivative (N j : ℕ) {f : ℝ → Plane} (cf : Continuous f)
    (pf : Function.Periodic f (2*π)) {M : ℝ} (b : ∀ t, ‖f t‖ ≤ M) (x : ℝ) :
    ‖iteratedDeriv j ((dirichlet N).apply f) x‖ ≤ 3*((N:ℝ)+1)^(j+1)*M := by
  rw [cut_formula N j cf pf]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := 3*((N:ℝ)+1)^(j+1)/(2*π)*M) ?_).trans ?_
  · intro t _
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (kernel_bound N j _) (b t) (norm_nonneg _) (by positivity)
  · rw [sub_zero,abs_of_pos two_pi_pos,mul_right_comm,div_mul_cancel₀ _ two_pi_pos.ne']

end PlasmaLean.Circular.Construction.Flow.CircleEquation
