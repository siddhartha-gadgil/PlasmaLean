/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphPulseGrowth
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Comparison of two regularizations of a skew evolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Skew

open Real Set
open scoped RealInnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  (K : X →L[ℝ] X) (sk : ∀ x, ⟪K x,x⟫ = 0) (B : X →L[ℝ] X)

include sk in
theorem compare_point {ε δ M : ℝ} (pe : 0 < ε) (pd : 0 < δ)
    {u v a b : X} (e : K a - ε • a = u) (d : K b - δ • b = v)
    (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) :
    ⟪u-v,(a+B u)-(b+B v)⟫ ≤ (ε+δ)*M^2 + ‖B‖*‖u-v‖^2 := by
  have real_inner_le_norm_mul_norm (x y : X) : ⟪x,y⟫ ≤ ‖x‖ * ‖y‖ :=
    (le_abs_self _).trans (abs_real_inner_le_norm x y)
  rw [show a+B u-(b+B v) = (a-b) + B (u-v) by rw [map_sub]; abel,inner_add_right]
  apply add_le_add
  · have c : ⟪a,b⟫ ≤ M^2 :=
      (real_inner_le_norm_mul_norm a b).trans
        ((mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)).trans_eq (sq M).symm)
    rw [← e,← d,show K a-ε • a-(K b-δ • b) = K (a-b) - ε • a + δ • b by
      rw [map_sub]; abel,inner_add_left,inner_sub_left,sk,real_inner_smul_left,
      real_inner_smul_left,inner_sub_right,inner_sub_right,real_inner_comm a b,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    linarith only [mul_le_mul_of_nonneg_left c (add_pos pe pd).le,
      mul_nonneg pe.le (sq_nonneg ‖a‖),mul_nonneg pd.le (sq_nonneg ‖b‖)]
  · exact (real_inner_le_norm_mul_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _)).trans_eq (by ring))


theorem estimate {f g : ℝ → ℝ} {D c t : ℝ} (pc : 0 ≤ c) (pD : 0 ≤ D)
    (init : f 0 = 0) (df : ∀ s, HasDerivAt f (g s) s)
    (b : ∀ s ∈ Icc 0 t, g s ≤ D + c*f s) (ht : 0 ≤ t) :
    f t ≤ Real.exp (c*t) * (D*t) := by
  let F (s : ℝ) := Real.exp (-(c*s))*f s - D*s
  have d (s : ℝ) : HasDerivAt F (Real.exp (-(c*s))*(g s-c*f s)-D) s := by
    convert ((((hasDerivAt_id' s).const_mul c).neg.exp.mul (df s)).sub
      ((hasDerivAt_id' s).const_mul D)) using 1
    simp only [Pi.neg_apply]
    ring
  have a : AntitoneOn F (Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact (continuous_iff_continuousAt.mpr fun s => (d s).continuousAt).continuousOn
    · exact fun s _ => (d s).differentiableAt.differentiableWithinAt
    · intro s hs
      have h := interior_subset hs
      rw [(d s).deriv,sub_nonpos]
      have e : Real.exp (-(c*s)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg pc h.1))
      exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (b s h))
        (exp_pos _).le).trans (mul_le_of_le_one_left pD e)
  have l := a (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  simp only [F,init,mul_zero,sub_zero,sub_nonpos] at l
  simpa only [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] using
    mul_le_mul_of_nonneg_left l (exp_pos (c*t)).le

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Skew
