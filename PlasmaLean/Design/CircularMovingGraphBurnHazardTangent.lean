/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnHazardLaunch

/-! # Supporting exponentials for velocity-selective depletion -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open MeasureTheory Set PlasmaLean.Circular.Construction.Flow.Persist.Burn


/-- A scalar strong remainder for the logarithm on the survival range. -/
theorem survival_remainder {z a : ℝ} (hz : z ∈ Ioc (0:ℝ) 1)
    (ha : a ∈ Ioc (0:ℝ) 1) :
    (z-a)^2 ≤ 2*(z-a-a*(Real.log z-Real.log a)) := by
  let f := fun r => 2*(r-a-a*(Real.log r-Real.log a))-(r-a)^2
  have df (r) (hr : 0 < r) : HasDerivAt f (2*(r-a)*(1-r)/r) r := by
    have u := (hasDerivAt_id' r).sub_const a
    convert ((u.sub (((Real.hasDerivAt_log hr.ne').sub_const (Real.log a)).const_mul a)).const_mul
      2).sub (u.pow 2) using 1
    field_simp
    ring
  have mv {u v : ℝ} (hu : 0 < u) (lt : u < v) :
      ∃ r ∈ Ioo u v, 2*(r-a)*(1-r)/r = (f v-f u)/(v-u) := by
    obtain ⟨r,hr,e⟩ := exists_deriv_eq_slope f lt
      (fun r h => (df r (hu.trans_le h.1)).continuousAt.continuousWithinAt)
      (fun r h => (df r (hu.trans h.1)).differentiableAt.differentiableWithinAt)
    rw [(df r (hu.trans hr.1)).deriv] at e; exact ⟨r,hr,e⟩
  suffices f a ≤ f z by simp only [f] at this; linarith
  rcases lt_trichotomy a z with h|rfl|h
  · obtain ⟨r,hr,e⟩ := mv ha.1 h
    have s : 0 ≤ (f z-f a)/(z-a) := e ▸ div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hr.1.le))
        (sub_nonneg.mpr (hr.2.le.trans hz.2))) (ha.1.trans hr.1).le
    exact sub_nonneg.mp (by simpa using (le_div_iff₀ (sub_pos.mpr h)).mp s)
  · exact le_rfl
  · obtain ⟨r,hr,e⟩ := mv hz.1 h
    have s : (f a-f z)/(a-z) ≤ 0 := e ▸ div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (by norm_num) (sub_nonpos.mpr hr.2.le))
        (sub_nonneg.mpr (hr.2.le.trans ha.2))) (hz.1.trans hr.1).le
    exact sub_nonpos.mp (by simpa using (div_le_iff₀ (sub_pos.mpr h)).mp s)

theorem power_tangent {z p : ℝ} (hz : 0 < z) (hp : p ∈ Icc (0:ℝ) 1) (c : ℝ) :
    z ^ p ≤ Real.exp (-c*p) * (1 + p*(Real.exp c*z-1)) := by
  have w := convexOn_exp.2 (Set.mem_univ (c+Real.log z)) (Set.mem_univ 0)
    hp.1 (sub_nonneg.mpr hp.2) (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_add,Real.exp_log hz,Real.exp_zero] at w
  rw [Real.rpow_def_of_pos hz]
  convert mul_le_mul_of_nonneg_left w (Real.exp_pos (-c*p)).le using 1
  · rw [← Real.exp_add]; congr 1; ring
  · ring

def tangentA (c : ℝ) := (1-Real.exp (-c))/c
def tangentB (c : ℝ) := (Real.exp c-1-c)/c^2

theorem power_integrated {z c : ℝ} (hz : 0 < z) (hc : 0 < c) :
    (∫ p in (0:ℝ)..1, z^p) ≤ tangentA c + tangentB c*(z-Real.exp (-c)) := by
  let f := fun p => Real.exp (-c*p)*(1+p*(Real.exp c*z-1))
  let F := fun p => -Real.exp (-c*p)*(c+(1+c*p)*(Real.exp c*z-1))/c^2
  have df (p) : HasDerivAt F (f p) p := by
    convert (((((hasDerivAt_id' p).const_mul (-c)).exp.neg).mul
      (((((hasDerivAt_id' p).const_mul c).const_add 1).mul_const
        (Real.exp c*z-1)).const_add c)).div_const (c^2)) using 1
    unfold f
    simp only [Pi.neg_apply]
    field_simp
    ring
  have i : IntervalIntegrable f volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold f
    fun_prop
  have j : IntervalIntegrable (fun p : ℝ => z^p) volume 0 1 :=
    Continuous.intervalIntegrable (by simp_rw [Real.rpow_def_of_pos hz]; fun_prop) _ _
  refine le_trans (intervalIntegral.integral_mono_on zero_le_one j i
    (fun _ hp => power_tangent hz hp c)) ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p _ => df p) i]
  apply le_of_eq
  simp only [F,mul_one,mul_zero,Real.exp_zero,tangentA,tangentB,Real.exp_neg]
  field_simp
  ring


theorem tangent_constants :
    0.65 ≤ Real.exp (-0.43) ∧ tangentA 0.43 ∈ Icc 0 0.813 ∧
      tangentB 0.43 ∈ Icc 0 0.581 := by
  have e := Real.exp_bound' (x := 0.43) (by norm_num) (by norm_num) (n:=7) (by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial] at e
  have l := Real.add_one_le_exp 0.43
  have a : 0.65041 ≤ Real.exp (-0.43) := by
    rw [Real.exp_neg,le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    linarith
  have b := Real.exp_le_one_iff.mpr (by norm_num : (-0.43:ℝ) ≤ 0)
  unfold tangentA tangentB
  refine ⟨by linarith,⟨div_nonneg (sub_nonneg.mpr b) (by norm_num),?_⟩,?_,?_⟩ <;> norm_num at * <;> linarith

/-- An affine upper certificate in the launch mean, variance and log-survival.
The free coefficient 82 is chosen before integration. -/
theorem alpha_certificate {z ξ m : ℝ} (hz : z ∈ Ioc (0:ℝ) 1)
    (hx : 0 ≤ ξ) (hm : m ∈ Icc (0:ℝ) 69.1) :
    ξ*(∫ p in (0:ℝ)..1, z^p) ≤ 88.2*z + tangentA 0.43*(ξ-m) +
      (tangentB 0.43/164)*((ξ-m)^2-300) -
      ((88.2-tangentB 0.43*m)*Real.exp (-0.43))*(Real.log z+0.43) := by
  obtain ⟨ha,A,B⟩ := tangent_constants
  have ar : Real.exp (-0.43) ∈ Ioc (0:ℝ) 1 :=
    ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (by norm_num)⟩
  have h := survival_remainder hz ar
  rw [Real.log_exp] at h
  have n : 0 ≤ 88.2 - tangentB 0.43*(m+82) := by
    linarith only [mul_le_mul B.2 (add_le_add_left hm.2 82) (by linarith [hm.1]) (by norm_num)]
  have w : 0 ≤ z-Real.exp (-0.43)-Real.exp (-0.43)*(Real.log z- -0.43) :=
    by linarith [sq_nonneg (z-Real.exp (-0.43))]
  refine le_trans (mul_le_mul_of_nonneg_left (power_integrated hz.1
    (by norm_num : (0:ℝ) < 0.43)) hx) ?_
  linarith only [mul_nonneg n w,mul_le_mul_of_nonneg_left h B.1,
    mul_nonneg B.1 (sq_nonneg (ξ-m-82*(z-Real.exp (-0.43)))),
    mul_le_mul A.2 hm.2 hm.1 (by norm_num),B.2,ha]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
