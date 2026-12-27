/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOrbitDifferenceBound

/-! # Mean values for finite differences in a closed convex set -/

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


private theorem scalar_stencil (c : ContDiffAt ℝ n F 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ t h : ℝ, 0 ≤ t → 0 < h → t+n*h < r →
      ∀ L : E →L[ℝ] ℝ, ∃ u ∈ Icc t (t+n*h),
      L (Δ_[h] ^[n] F t) = h^n * L (iteratedDeriv n F u) := by
  induction n generalizing F with
  | zero => exact ⟨1,one_pos,fun t _ _ _ _ _ => ⟨t,by simp,by simp⟩⟩
  | succ n ih =>
    obtain ⟨r,pr,d⟩ := Metric.mem_nhds_iff.mp (c.eventually (by simp))
    obtain ⟨s,ps,b⟩ := ih (F := deriv F) (c.derivWithin (by simp))
    refine ⟨min r s,lt_min pr ps,?_⟩
    intro t h ht hh lt L
    simp only [Nat.cast_add,Nat.cast_one,lt_min_iff] at lt ⊢
    have df (y : ℝ) (hy : y ∈ Icc t (t+h)) :
        HasDerivAt (L ∘ Δ_[h] ^[n] F) (L (Δ_[h] ^[n] (deriv F) y)) y :=
      L.hasFDerivAt.comp_hasDerivAt y (diff_deriv n (ht.trans hy.1) hh.le
        (show y+n*h < r by linarith [hy.2])
        (fun _ m => (show ContDiffAt ℝ (↑(n+1 : ℕ)) F _ from d m).differentiableAt (by simp)))
    obtain ⟨y,hy,e⟩ := exists_hasDerivAt_eq_slope _ (fun z => L (Δ_[h] ^[n] (deriv F) z))
      (lt_add_of_pos_right t hh) (fun y m => (df y m).continuousAt.continuousWithinAt)
      (fun y m => df y (Ioo_subset_Icc_self m))
    obtain ⟨u,hu,a⟩ := b y h (ht.trans hy.1.le) hh (by linarith [hy.2]) L
    refine ⟨u,⟨hy.1.le.trans hu.1,by linarith [hu.2,hy.2]⟩,?_⟩
    rw [add_sub_cancel_left,eq_div_iff hh.ne',a] at e
    rw [Function.iterate_succ_apply',fwdDiff,map_sub,iteratedDeriv_succ',pow_succ]
    simp only [Function.comp_apply] at e
    linarith

/-- A normalized forward difference stays in any closed convex constraint
holding for the top derivative near zero. The time stencil may be shifted. -/
theorem stencil_mem {S : Set E} (cv : Convex ℝ S) (cl : IsClosed S)
    (c : ContDiffAt ℝ n F 0) (bd : ∀ᶠ t in 𝓝 (0:ℝ), iteratedDeriv n F t ∈ S) (a : ℕ) :
    ∀ᶠ j in atTop, ((dyStep j)^n)⁻¹ • Δ_[dyStep j] ^[n] F (a • dyStep j) ∈ S := by
  obtain ⟨r,pr,b⟩ := scalar_stencil c
  obtain ⟨s,ps,d⟩ := Metric.mem_nhds_iff.mp bd
  have t := dyStep_zero.const_mul ((a:ℝ)+n)
  rw [mul_zero] at t
  filter_upwards [t.eventually (gt_mem_nhds (lt_min pr ps))] with j hj
  rw [add_mul,lt_min_iff] at hj
  rw [nsmul_eq_mul]
  by_contra bad
  obtain ⟨L,m,le,gt⟩ := geometric_hahn_banach_closed_point cv cl bad
  have p := dyStep_pos j
  obtain ⟨u,hu,e⟩ := b _ _ (by positivity) p hj.1 L
  have z : 0 ≤ u := le_trans (by positivity) hu.1
  have h := le _ (d (show u ∈ ball 0 s by simpa [Real.dist_eq,abs_of_nonneg z] using hu.2.trans_lt hj.2))
  rw [map_smul,smul_eq_mul,e,inv_mul_cancel_left₀ (by positivity)] at gt
  exact gt.not_ge h.le

end PlasmaLean.Circular.Construction.Flow.Persist.Frequency
