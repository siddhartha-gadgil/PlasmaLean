/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform energy estimates for a regularized skew evolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Skew
open scoped RealInnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (K : X →L[ℝ] X) (sk : ∀ x, ⟪K x,x⟫ = 0)
    (A B : X →L[ℝ] X) {ε : ℝ} (p : 0 < ε)
    (eq : ∀ x, K (A x) - ε • A x = x)

/-- Bounded generator flow, with A a resolvent and B a bounded perturbation. -/
def path (x : X) (t : ℝ) := NormedSpace.exp (t • (A+B)) x

omit [CompleteSpace X] in
theorem path_zero (x : X) : path A B x 0 = x := by
  simp [path, NormedSpace.exp_zero]

theorem path_deriv (x : X) (t : ℝ) :
    HasDerivAt (path A B x) (A (path A B x t) + B (path A B x t)) t := by
  let ev := ContinuousLinearMap.apply ℝ X x
  exact ev.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' (A+B) t)

omit [CompleteSpace X] in
theorem path_commute (x : X) (t : ℝ) :
    A (path A B x t) + B (path A B x t) = path A B (A x + B x) t := by
  have c := ((Commute.refl (A+B)).smul_right t).exp_right
  exact congrArg (fun F : X →L[ℝ] X => F x) c.eq

include sk p eq

omit [CompleteSpace X] p in
/-- Skewness of the original operator makes the regularized evolution dissipative. -/
theorem resolvent_inner (x : X) : ⟪x,A x⟫ = -ε * ‖A x‖^2 := by
  conv_lhs => lhs; rw [← eq x]
  rw [inner_sub_left,sk,real_inner_smul_left,real_inner_self_eq_norm_sq,zero_sub,neg_mul]

theorem path_bound (x : X) {t : ℝ} (ht : 0 ≤ t) :
    ‖path A B x t‖ ≤ Real.exp (‖B‖*t)*‖x‖ := by
  let y := path A B x
  let F := fun s => Real.exp (-(2*‖B‖*s)) * ‖y s‖^2
  have d (s : ℝ) : HasDerivAt F (Real.exp (-(2*‖B‖*s)) *
      (2*⟪y s,A (y s)+B (y s)⟫ - 2*‖B‖*‖y s‖^2)) s := by
    have e := (((hasDerivAt_id' s).const_mul (2*‖B‖)).neg).exp
    convert e.mul (path_deriv A B x s).norm_sq using 1
    simp only [y,Pi.neg_apply]
    ring
  have mono : Antitone F := by
    apply antitone_of_deriv_nonpos (fun s => (d s).differentiableAt)
    intro s
    rw [(d s).deriv,inner_add_right,resolvent_inner K sk A eq]
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    have b := ((le_abs_self _).trans (abs_real_inner_le_norm (y s) (B (y s)))).trans
      (mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _))
    nlinarith only [b,mul_nonneg p.le (sq_nonneg ‖A (y s)‖)]
  have w := mul_le_mul_of_nonneg_left (mono ht) (Real.exp_pos (2*‖B‖*t)).le
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add, show ‖B‖*t+‖B‖*t = 2*‖B‖*t by ring]
  simpa only [F,y,path_zero,← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,
    one_mul,mul_zero,neg_zero,add_zero] using w

theorem path_sub_bound (x y : X) {t : ℝ} (ht : 0 ≤ t) :
    ‖path A B x t - path A B y t‖ ≤ Real.exp (‖B‖*t)*‖x-y‖ := by
  simpa only [path,map_sub] using path_bound K sk A B p eq (x-y) ht

/-- On initial vectors in the range of K, the resolvent along the path is
uniformly controlled without any factor diverging as ε goes to zero. -/
theorem path_regular_bound (initial : ∀ x, ‖A (K x)‖ ≤ ‖x‖) (x : X) {t : ℝ} (ht : 0 ≤ t) :
    ‖A (path A B (K x) t)‖ ≤ Real.exp (‖B‖*t)*(‖x‖ + 2*‖B‖*‖K x‖) := by
  have dv := path_bound K sk A B p eq (A (K x) + B (K x)) ht
  rw [← path_commute] at dv
  have w := dv.trans (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add (initial x) (B.le_opNorm _))) (Real.exp_pos _).le)
  have b := (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (path_bound K sk A B p eq (K x) ht) (norm_nonneg _))
  refine le_trans (norm_le_insert' _ (-B (path A B (K x) t))) ?_
  rw [norm_neg,sub_neg_eq_add]
  linarith only [w,b]

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Skew
