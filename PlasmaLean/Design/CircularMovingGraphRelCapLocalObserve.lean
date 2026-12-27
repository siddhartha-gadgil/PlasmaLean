/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCapLocal

/-! # Uniform local bounds at a fixed momentum stop -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species Average
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
namespace CapLocal
variable (k : MaxwellGroup.Kernel)
    (mass : (∫ x, ‖k.f x‖) ≤ 1)
    (off : ∀ x, 1 < ‖x‖ → k.f x = 0)

include mass in
theorem pointwise (U : MaxwellGroup.State) (x : Space) :
    ‖k.observe U x‖ ^ 2 ≤ ∫ y, ‖k.f (x-y)‖ * ‖U y‖^2 := by
  let r := ‖k.observe U x‖
  have i := ((integrable_comp_sub_left (fun z => ‖k.f z‖) x).mpr (kernel_int k))
  have j : Integrable (fun y => ‖k.f (x-y)‖ * ‖U y‖^2) := by
    obtain ⟨C,c⟩ := k.compact.exists_bound_of_continuous k.smooth.continuous
    apply ((sq_int U).const_mul C).mono' (i.aestronglyMeasurable.mul
      (sq_int U).aestronglyMeasurable)
    filter_upwards with y
    simp only [Pi.mul_apply,Real.norm_of_nonneg (show 0 ≤ ‖k.f (x-y)‖ * ‖U y‖^2 by positivity)]
    exact mul_le_mul_of_nonneg_right (c _) (sq_nonneg _)
  have v : 2*r*r ≤ ∫ y, ‖k.f (x-y)‖ * ‖U y‖^2 + ‖k.f (x-y)‖ * r^2 := by
    have l : r ≤ ∫ y, ‖k.f (x-y) • U y‖ := norm_integral_le_integral_norm _
    refine (mul_le_mul_of_nonneg_left l (by unfold r; positivity : 0 ≤ 2*r)).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg ?_ (j.add (i.mul_const (r^2))) ?_
    · filter_upwards with y
      unfold r
      positivity
    filter_upwards with y
    simp only [norm_smul]
    nlinarith [mul_nonneg (norm_nonneg (k.f (x-y))) (sq_nonneg (‖U y‖-r))]
  rw [integral_add j (i.mul_const _),integral_mul_const,
    integral_sub_left_eq_self (fun z => ‖k.f z‖)] at v
  change r^2 ≤ _
  nlinarith [mul_le_mul_of_nonneg_right mass (sq_nonneg r)]

include mass in
theorem observe_ball (U : MaxwellGroup.State) (a : Space) (R : ℝ) :
    (∫ x in ball a R, ‖k.observe U x‖^2) ≤ ∫ y, ‖U y‖^2 := by
  let g := fun x y : Space => ‖k.f (x-y)‖ * ‖U y‖^2
  have d (y : Space) : (∫ x, g x y) = (∫ x, ‖k.f x‖) * ‖U y‖^2 := by
    unfold g
    rw [integral_mul_const,integral_sub_right_eq_self (fun z => ‖k.f z‖)]
  have j : Integrable (Function.uncurry g) (volume.prod volume) := by
    have mk := k.smooth.continuous.measurable
    have mu := (Lp.stronglyMeasurable U).measurable
    apply (integrable_prod_iff' (show AEStronglyMeasurable (Function.uncurry g)
      (volume.prod volume) from by
        apply Measurable.aestronglyMeasurable
        unfold Function.uncurry g
        fun_prop)).mpr
    constructor
    · filter_upwards with y
      change Integrable (fun x => ‖k.f (x-y)‖ * ‖U y‖^2)
      apply Integrable.mul_const
      simp_rw [show ∀ x : Space, k.f (x-y) = k.f (y-x) from fun x => by
        rw [← k.even (x-y),neg_sub]]
      exact (integrable_comp_sub_left (fun z => ‖k.f z‖) y).mpr (kernel_int k)
    apply ((sq_int U).const_mul (∫ x, ‖k.f x‖)).congr
    filter_upwards with y
    simp only [Function.uncurry,← d y]
    apply integral_congr_ae
    filter_upwards with x
    exact (Real.norm_of_nonneg (show 0 ≤ g x y by unfold g; positivity)).symm
  have i : Integrable (fun x => ∫ y, g x y) := j.integral_prod_left
  have p (x) : ‖k.observe U x‖^2 ≤ ∫ y, g x y := pointwise k mass U x
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) i.integrableOn
    (ae_of_all _ p)).trans ?_
  refine (setIntegral_le_integral i (ae_of_all _ fun x =>
    (sq_nonneg _).trans (p x))).trans ?_
  rw [integral_integral_swap (f:=g) j]
  simp_rw [d]
  rw [integral_const_mul]
  exact mul_le_of_le_one_left (integral_nonneg fun _ => sq_nonneg _) mass

include mass off in
theorem observe_local (U : MaxwellGroup.State) (a : Space) (R : ℝ) :
    (∫ x in ball a R, ‖k.observe U x‖^2) ≤ ‖localization a (R+1) U‖^2 := by
  have eq (x) (h : x ∈ ball a R) :
      k.observe U x = k.observe (localize a (R+1) U) x := by
    apply integral_congr_ae
    filter_upwards [localized a (R+1) U] with y e
    by_cases b : y ∈ ball a (R+1)
    · rw [e,indicator_of_mem b]
    have d : 1 < ‖x-y‖ := by
      rw [← dist_eq_norm,dist_comm]
      rw [mem_ball,not_lt] at b
      linarith [dist_triangle y x a,mem_ball.mp h]
    simp [off _ d]
  rw [setIntegral_congr_fun measurableSet_ball (show EqOn (fun x => ‖k.observe U x‖^2)
    (fun x => ‖k.observe (localize a (R+1) U) x‖^2) (ball a R) from
      fun x h => by simp only [eq x h])]
  refine (observe_ball k mass _ _ _).trans ?_
  rw [local_norm,ballEnergy,← integral_indicator measurableSet_ball]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [localized a (R+1) U] with x e
  rw [e]
  by_cases b : x ∈ ball a (R+1) <;> simp [b]

theorem readE_local {T : ℝ} (p : 0 ≤ T) (u : History T)
    (mass : (∫ x, ‖k.f x‖) ≤ 1) (off : ∀ x, 1 < ‖x‖ → k.f x = 0)
    (a : Space) (R t : ℝ) :
    (∫ x in ball a R, ‖(E k p u).val t x‖^2) ≤
      ‖localization a (R+1) (u (projIcc 0 T p t))‖^2 := by
  let U := u (projIcc 0 T p t)
  refine le_trans ?_ (observe_local k mass off U a R)
  have i : IntegrableOn (fun x => ‖k.observe U x‖^2) (ball a R) := (((k.observe_smooth U).continuous.norm.pow 2).continuousOn.integrableOn_compact
    (isCompact_closedBall a R)).mono_set ball_subset_closedBall
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) i
  exact ae_of_all _ fun x => pow_le_pow_left₀ (norm_nonneg _) (readE_bound (k.observe U x)) 2

theorem readB_local {T : ℝ} (p : 0 ≤ T) (u : History T) (D : Flight.Field)
    (mass : (∫ x, ‖k.f x‖) ≤ 1) (off : ∀ x, 1 < ‖x‖ → k.f x = 0)
    (a : Space) (R t : ℝ) :
    (∫ x in ball a R, ‖(B k p D u).val t x‖^2) ≤
      2*‖readB‖^2 * ‖localization a (R+1) (u (projIcc 0 T p t))‖^2 +
        2*(∫ x in ball a R, ‖D.val t x‖^2) := by
  let U := u (projIcc 0 T p t)
  have i : IntegrableOn (fun x => ‖k.observe U x‖^2) (ball a R) := (((k.observe_smooth U).continuous.norm.pow 2).continuousOn.integrableOn_compact
    (isCompact_closedBall a R)).mono_set ball_subset_closedBall
  have d : Continuous (D.val t) := D.cont.comp (continuous_const.prodMk continuous_id)
  have j : IntegrableOn (fun x => ‖D.val t x‖^2) (ball a R) := ((d.norm.pow 2).continuousOn.integrableOn_compact
    (isCompact_closedBall a R)).mono_set ball_subset_closedBall
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left
    (observe_local k mass off U a R) (by positivity : 0 ≤ 2*‖readB‖^2)) _)
  rw [← integral_const_mul,← integral_const_mul,← integral_add (i.const_mul _) (j.const_mul _)]
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    ((i.const_mul _).add (j.const_mul _))
  filter_upwards with x
  have e := (norm_add_le (readB (k.observe U x)) (D.val t x)).trans
    (add_le_add_left (readB.le_opNorm _) _)
  refine (pow_le_pow_left₀ (norm_nonneg _) e 2).trans ?_
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖readB‖ * ‖k.observe U x‖ - ‖D.val t x‖)]

end CapLocal
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
