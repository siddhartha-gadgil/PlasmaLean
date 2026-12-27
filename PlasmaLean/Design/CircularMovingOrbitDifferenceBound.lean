/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOrbitDifference

/-! # Local regularity and bounds for dyadic increments -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Frequency
open scoped fwdDiff


open Filter Topology Metric Set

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

/-- A bound uniform over all stencils to the right of zero within a fixed interval. -/
theorem local_difference (c : ContDiffAt ℝ n F 0) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ t h : ℝ, 0 ≤ t → 0 ≤ h → t+n*h < r →
      ‖Δ_[h] ^[n] F t‖ ≤ C * h^n := by
  induction n generalizing F with
  | zero =>
    obtain ⟨r,pr,b⟩ := Metric.mem_nhds_iff.mp (c.continuousAt.norm.eventually
      (gt_mem_nhds (lt_add_one ‖F 0‖)))
    refine ⟨r,‖F 0‖+1,pr,by positivity,?_⟩
    intro t h ht _ lt
    simp only [Nat.cast_zero,zero_mul,add_zero] at lt
    rw [pow_zero,mul_one]
    exact le_of_lt (b (show t ∈ ball 0 r by simpa [Real.dist_eq,abs_of_nonneg ht] using lt))
  | succ n ih =>
    obtain ⟨r,pr,d⟩ := Metric.mem_nhds_iff.mp (c.eventually (by simp))
    obtain ⟨s,C,ps,pc,b⟩ := ih (F := deriv F) (c.derivWithin (by simp))
    refine ⟨min r s,C,lt_min pr ps,pc,?_⟩
    intro t h ht hh lt
    simp only [Nat.cast_add,Nat.cast_one,lt_min_iff] at lt
    have df (y : ℝ) (hy : y ∈ Icc t (t+h)) :
        HasDerivWithinAt (Δ_[h] ^[n] F) (Δ_[h] ^[n] (deriv F) y) (Icc t (t+h)) y :=
      (diff_deriv n (ht.trans hy.1) hh (show y+n*h < r by linarith [hy.2])
        (fun _ m => (show ContDiffAt ℝ (↑(n+1 : ℕ)) F _ from d m).differentiableAt (by simp))).hasDerivWithinAt
    have bd (y : ℝ) (hy : y ∈ Icc t (t+h)) : ‖Δ_[h] ^[n] (deriv F) y‖ ≤ C * h^n :=
      b y h (ht.trans hy.1) hh (by linarith [hy.2])
    have le := le_add_of_nonneg_right (a := t) hh
    have a := (convex_Icc t (t+h)).norm_image_sub_le_of_norm_hasDerivWithin_le df bd
      (left_mem_Icc.mpr le) (right_mem_Icc.mpr le)
    rw [add_sub_cancel_left,Real.norm_of_nonneg hh,mul_assoc,← pow_succ] at a
    rw [Function.iterate_succ_apply']
    exact a


theorem dyStep_pos (j : ℕ) : 0 < dyStep j := by unfold dyStep; positivity

theorem dyStep_zero : Tendsto dyStep atTop (𝓝 0) := by
  unfold dyStep
  simpa [one_div,inv_pow] using
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)

/-- Uniform dyadic bounds for any fixed shift counted in steps.
The finitely many stencils outside the regularity neighborhood are absorbed
in the constant. -/
theorem dyadic_difference (c : ContDiffAt ℝ n F 0) (a : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ‖Δ_[dyStep j] ^[n] F (a • dyStep j)‖ ≤ C * dyStep j ^ n := by
  obtain ⟨r,C,pr,pc,b⟩ := local_difference c
  have t := (dyStep_zero.const_mul ((a:ℝ)+n))
  rw [mul_zero] at t
  obtain ⟨N,hN⟩ := eventually_atTop.1 (t.eventually (gt_mem_nhds pr))
  let y (j : ℕ) := ‖Δ_[dyStep j] ^[n] F (a • dyStep j)‖ / dyStep j ^ n
  let M := ∑ j ∈ Finset.range N, y j
  refine ⟨max C M,pc.trans (le_max_left _ _),?_⟩
  intro j
  have p := dyStep_pos j
  rcases lt_or_ge j N with hj|hj
  · rw [← div_le_iff₀ (by positivity)]
    apply le_trans _ (le_max_right _ _)
    exact Finset.single_le_sum (f := y) (fun l _ => div_nonneg (norm_nonneg _)
      (pow_nonneg (dyStep_pos l).le _)) (Finset.mem_range.mpr hj)
  · rw [nsmul_eq_mul]
    exact (b _ _ (by positivity) p.le (by simpa only [add_mul] using hN j hj)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

theorem half_orbit_smooth (c : ContDiffAt ℝ (↑(n+1 : ℕ)) F 0) : HalfOrbit n F := by
  obtain ⟨C,_,h⟩ := dyadic_difference c 0
  simp only [zero_smul] at h
  exact SquareSteps.of_power (x := fun j => Δ_[dyStep j] ^[n+1] F 0) h

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Mixed terms of a product need only the corresponding integer
derivatives on each factor. -/
theorem dyadic_product {a b : ℕ} {A : ℝ → E →L[ℝ] G}
    (dA : ContDiffAt ℝ a A 0) (dv : ContDiffAt ℝ b F 0) :
    ∃ C : ℝ, ∀ j,
      ‖(Δ_[dyStep j] ^[a] A 0) (Δ_[dyStep j] ^[b] F (a • dyStep j))‖ ≤ C * dyStep j ^ (a+b) := by
  obtain ⟨C,pc,x⟩ := dyadic_difference dA 0
  obtain ⟨D,_,y⟩ := dyadic_difference dv a
  simp only [zero_smul] at x
  refine ⟨C*D,fun j => ((Δ_[dyStep j] ^[a] A 0).le_opNorm _).trans ?_⟩
  have p := dyStep_pos j
  rw [pow_add,mul_mul_mul_comm]
  exact mul_le_mul (x j) (y j) (norm_nonneg _) (by positivity)

end PlasmaLean.Circular.Construction.Flow.Persist.Frequency
