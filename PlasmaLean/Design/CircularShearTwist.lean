/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRigidDerivative
public import PlasmaLean.Design.CircularCircleReduction
public import Mathlib.Basic.Real.Sign


/-! # Uniform signed twist on the closed action strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Real PlasmaLean.Circular.CoilControl.Newton

open Set

open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control

theorem CircleInput.signed_twist {τ s r : ℝ} {E : Plane → Plane} (h : CircleInput τ s r E) :
    ∃ c : ℝ, 0 < c ∧ ∀ x I, I ∈ Icc (1:ℝ) 5 →
      c ≤ Real.sign τ * deriv (fun t => (twistStep τ s E (x,t)).1) I := by
  have sm := h.2.2.2.1
  let S := Icc (0:ℝ) (2*π) ×ˢ Icc (1:ℝ) 5
  have compact : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have ne : S.Nonempty := ⟨(0,1),⟨le_rfl,two_pi_pos.le⟩,le_rfl,by norm_num⟩
  have cont : ContinuousOn (fun z => ‖fderiv ℝ E z‖) S :=
    fun z hz => ((sm.2 z hz).1.continuousAt_fderiv (by norm_num)).norm.continuousWithinAt
  obtain ⟨z,hz,max⟩ := compact.exists_isMaxOn ne cont
  have margin := (sm.2 z hz).2 1 (by norm_num)
  rw [norm_iteratedFDeriv_one] at margin
  refine ⟨s^2 * (|τ|-‖fderiv ℝ E z‖), mul_pos (sq_pos_of_ne_zero h.2.1)
    (sub_pos.mpr margin),?_⟩
  intro x I hi
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos x 0
  rw [zero_add] at hm
  let a : Plane := (-(m • (2*π)),0)
  have ha : (x,I)+a ∈ S := by
    simpa only [S,a,mem_prod,Prod.fst_add,Prod.snd_add,← sub_eq_add_neg,add_zero] using
      And.intro (Ico_subset_Icc_self hm) hi
  have eq : (fun y => E (y+a)) = E := by
    funext y
    have per : Function.Periodic (fun t => E (t,y.2)) (2*π) := fun t => sm.1 (t,y.2)
    rw [show y+a = (y.1 - m • (2*π),y.2) by ext <;> simp [a,sub_eq_add_neg]]
    exact per.sub_zsmul_eq (x := y.1) m
  let D := fderiv ℝ E (x,I)
  have bd : ‖D‖ ≤ ‖fderiv ℝ E z‖ := by
    change ‖fderiv ℝ E (x,I)‖ ≤ _
    conv_lhs => rw [← eq,fderiv_comp_add_right]
    exact max ha
  have small : |(D (0,1)).1| ≤ ‖fderiv ℝ E z‖ := by
    rw [← Real.norm_eq_abs]
    refine ((norm_fst_le _).trans (D.le_opNorm _)).trans ?_
    simpa [Prod.norm_def] using bd
  have line : HasDerivAt (fun t : ℝ => (x,t)) ((0,1) : Plane) I :=
    (hasDerivAt_const I x).prodMk (hasDerivAt_id' I)
  have c := (sm.global (x,I) hi).1
  have de : HasDerivAt (fun t => (E (x,t)).1) (D (0,1)).1 I :=
    ((c.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt I line).fst
  have d := ((((hasDerivAt_id' I).const_mul τ).add de).const_mul (s^2)).const_add
    (x + omega*(2*π))
  simp only [Pi.add_apply,mul_one] at d
  change _ ≤ Real.sign τ * deriv (fun t => x + omega*(2*π) + s^2 * (τ*t + (E (x,t)).1)) I
  rw [d.deriv,mul_left_comm (Real.sign τ)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rcases lt_or_gt_of_ne h.1 with hn|hp
  · rw [Real.sign_of_neg hn, abs_of_neg hn]
    linarith [(abs_le.mp small).2]
  · rw [Real.sign_of_pos hp, abs_of_pos hp]
    linarith [(abs_le.mp small).1]

end PlasmaLean.Circular.Construction.Flow
