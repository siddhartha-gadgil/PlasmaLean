/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOrbitCost

/-! # Uniform dyadic estimates from local joint regularity -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Frequency
open Set Fields Filter Topology MeasureTheory Real Metric
open CoilControl CoilControl.Newton
open scoped ContDiff fwdDiff


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {F : ℝ → E}

private theorem diff_deriv (n : ℕ) {r t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h)
    (lt : t+n*h < r) (d : ∀ y ∈ ball (0:ℝ) r, DifferentiableAt ℝ F y) :
    HasDerivAt (Δ_[h] ^[n] F) (Δ_[h] ^[n] (deriv F) t) t := by
  induction n generalizing t with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at lt
    exact (d t (by simpa [Real.dist_eq,abs_of_nonneg ht] using lt)).hasDerivAt
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    simp only [Nat.cast_add,Nat.cast_one] at lt
    have a := ih (t := t+h) (add_nonneg ht hh) (by linarith)
    have b := ih ht (by linarith)
    have e : HasDerivAt (fun y => Δ_[h] ^[n] F (y+h))
        (Δ_[h] ^[n] (deriv F) (t+h)) t := by
      simpa [Function.comp_def] using a.scomp t ((hasDerivAt_id' t).add_const h)
    exact e.sub b


variable {A : Space → ℝ → E} {K : Set Space}

private theorem nearby_difference {x : Space}
    (c : ContDiffAt ℝ n (Function.uncurry A) (x,0)) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ z ∈ ball x r, ∀ t h : ℝ, 0 ≤ t → 0 ≤ h → t+n*h < r →
      ‖Δ_[h] ^[n] (A z) t‖ ≤ C * h^n := by
  induction n generalizing A with
  | zero =>
    obtain ⟨r,pr,b⟩ := Metric.mem_nhds_iff.mp (c.continuousAt.norm.eventually
      (gt_mem_nhds (lt_add_one ‖A x 0‖)))
    refine ⟨r,‖A x 0‖+1,pr,by positivity,?_⟩
    intro z hz t h ht _ lt
    simp only [Nat.cast_zero,zero_mul,add_zero] at lt
    rw [pow_zero,mul_one]
    exact le_of_lt (b (show (z,t) ∈ ball (x,(0:ℝ)) r by
      simpa [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,abs_of_nonneg ht] using
        And.intro (mem_ball.mp hz) lt))
  | succ n ih =>
    obtain ⟨r,pr,d⟩ := Metric.mem_nhds_iff.mp (c.eventually (by simp))
    have dc : ContDiffAt ℝ n (Function.uncurry (fun z => deriv (A z))) (x,0) := by
      have cc : ContDiffAt ℝ (↑(n+1 : ℕ))
          (Function.uncurry (fun p : Space × ℝ => A p.1)) ((x,0),(0:ℝ)) :=
        c.comp (f := fun p : (Space × ℝ) × ℝ => (p.1.1,p.2)) ((x,0),0) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
      exact (cc.fderiv (m := n) contDiffAt_snd (by simp)).clm_apply contDiffAt_const
    obtain ⟨s,C,ps,pc,b⟩ := ih dc
    refine ⟨min r s,C,lt_min pr ps,pc,?_⟩
    intro z hz t h ht hh lt
    rw [mem_ball,lt_min_iff] at hz
    simp only [Nat.cast_add,Nat.cast_one,lt_min_iff] at lt
    have dz (y : ℝ) (hy : y ∈ ball (0:ℝ) r) : DifferentiableAt ℝ (A z) y := by
      have e : (z,y) ∈ ball (x,(0:ℝ)) r := by
        rw [mem_ball,Prod.dist_eq,max_lt_iff]
        exact ⟨hz.1,mem_ball.mp hy⟩
      have q : ContDiffAt ℝ (↑(n+1 : ℕ)) (Function.uncurry A) (z,y) := d e
      exact (q.differentiableAt (by simp)).comp y
        (differentiableAt_const _ |>.prodMk differentiableAt_id)
    have df (y : ℝ) (hy : y ∈ Icc t (t+h)) :
        HasDerivWithinAt (Δ_[h] ^[n] (A z)) (Δ_[h] ^[n] (deriv (A z)) y) (Icc t (t+h)) y :=
      (diff_deriv n (ht.trans hy.1) hh (show y+n*h < r by linarith [hy.2]) dz).hasDerivWithinAt
    have bd (y : ℝ) (hy : y ∈ Icc t (t+h)) : ‖Δ_[h] ^[n] (deriv (A z)) y‖ ≤ C * h^n :=
      b z (mem_ball.mpr hz.2) y h (ht.trans hy.1) hh (by linarith [hy.2])
    have le := le_add_of_nonneg_right (a := t) hh
    have a := (convex_Icc t (t+h)).norm_image_sub_le_of_norm_hasDerivWithin_le df bd
      (left_mem_Icc.mpr le) (right_mem_Icc.mpr le)
    rw [add_sub_cancel_left,Real.norm_of_nonneg hh,mul_assoc,← pow_succ] at a
    rw [Function.iterate_succ_apply']
    exact a


omit [NormedSpace ℝ E] in
/-- Pointwise increments are continuous functions of the spatial variable. -/
theorem continuous_delta (ca : ∀ t, Continuous (fun z => A z t)) (h t : ℝ) (k : ℕ) :
    Continuous (fun z => Δ_[h] ^[k] (A z) t) := by
  induction k generalizing t with
  | zero => exact ca t
  | succ k ih =>
    simp only [Function.iterate_succ_apply',fwdDiff]
    exact (ih _).sub (ih _)

/-- Joint local regularity near a compact set suffices to control every shifted stencil. -/
theorem uniform_delta (hK : IsCompact K) (ca : ∀ t, Continuous (fun z => A z t))
    (c : ∀ x ∈ K, ContDiffAt ℝ n (Function.uncurry A) (x,0)) (a : ℕ) :
    UniformStep n K (fun j x => Δ_[dyStep j] ^[n] (A x) (a • dyStep j)) := by
  have H : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop, ∀ z ∈ K,
      ‖Δ_[dyStep j] ^[n] (A z) (a • dyStep j)‖ ≤ C * dyStep j ^ n := by
    refine hK.induction_on (p := fun S => ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop, ∀ z ∈ S,
      ‖Δ_[dyStep j] ^[n] (A z) (a • dyStep j)‖ ≤ C * dyStep j ^ n) ?_ ?_ ?_ ?_
    · exact ⟨0,le_rfl,by simp⟩
    · intro S T sub ih
      obtain ⟨C,p,b⟩ := ih
      exact ⟨C,p,b.mono (fun j e z hz => e z (sub hz))⟩
    · intro S T ih jh
      obtain ⟨C,p,b⟩ := ih
      obtain ⟨D,q,r⟩ := jh
      refine ⟨max C D,p.trans (le_max_left _ _),?_⟩
      filter_upwards [b,r] with j bj rj z hz
      have pj := dyStep_pos j
      rcases hz with h|h
      · exact (bj z h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      · exact (rj z h).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    · intro x hx
      obtain ⟨r,C,pr,pc,b⟩ := nearby_difference (c x hx)
      refine ⟨ball x r,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ pr),C,pc,?_⟩
      have t := dyStep_zero.const_mul ((a:ℝ)+n)
      rw [mul_zero] at t
      filter_upwards [t.eventually (gt_mem_nhds pr)] with j hj z hz
      have pj := dyStep_pos j
      rw [nsmul_eq_mul]
      exact b z hz _ _ (by positivity) pj.le (by simpa only [add_mul] using hj)
  obtain ⟨C,p,b⟩ := H
  obtain ⟨N,hN⟩ := eventually_atTop.1 b
  choose B hB using fun j => hK.exists_bound_of_continuousOn
    (continuous_delta ca (dyStep j) (a • dyStep j) n).continuousOn
  let y (j : ℕ) := |B j| / dyStep j ^ n
  let M := ∑ j ∈ Finset.range N, y j
  refine ⟨max C M,p.trans (le_max_left _ _),?_⟩
  intro j z hz
  have pj := dyStep_pos j
  rcases lt_or_ge j N with hj|hj
  · rw [← div_le_iff₀ (by positivity)]
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans (b := y j) ?_ (Finset.single_le_sum (f := y) (fun l _ =>
      div_nonneg (abs_nonneg _) (pow_nonneg (dyStep_pos l).le _)) (Finset.mem_range.mpr hj))
    exact div_le_div_of_nonneg_right ((hB j z hz).trans (le_abs_self _)) (by positivity)
  · exact (hN j hj z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

omit [NormedSpace ℝ E] in
/-- Uniform control implies both types of cost on a compact set. -/
theorem UniformStep.cost {f : ℕ → Space → E} {k : ℕ} (hK : IsCompact K)
    (cf : ∀ j, Continuous (f j)) (a : UniformStep k K f) : DyCost n k K f := by
  obtain ⟨C,_,b⟩ := a
  have e : DyCost n 0 K (fun _ _ => (1:ℝ)) := by
    refine ⟨fun _ => continuous_const,fun _ => ?_,by simp⟩
    exact ⟨∫ x in K, ‖(1:ℝ)‖^2,integral_nonneg (fun _ => sq_nonneg _),by simp⟩
  simpa only [zero_add] using e.mixed hK cf (l := k) (C := C) (by simpa using b)
