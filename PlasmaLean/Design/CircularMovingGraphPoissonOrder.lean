/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphPoisson

/-! # Finite-order derivatives of global weak Poisson solutions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newtonian
open Fields Set Filter Topology MeasureTheory Metric
open scoped ENNReal

namespace Smooth
open Fields.QSRank Forms Vacuum
open scoped RealInnerProductSpace

variable {u f : Space → ℝ} {Ω : Set Space}


open scoped Pointwise

variable {n : ℕ}

/-- Place one derivative on the compact kernel and the remaining derivatives on the data. A cutoff on the first factor can be
chosen locally since the second has compact support. -/
private theorem convolution_step {g : Space → ℝ} (cu : ContDiff ℝ n u)
    (cg : ContDiff ℝ 1 g) (kg : HasCompactSupport g) :
    ContDiff ℝ (↑n + 1) (convolution u g (ContinuousLinearMap.mul ℝ ℝ) volume) := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  rw [contDiff_iff_contDiffAt]
  intro y
  have compact := kg.isCompact.neg.add (isCompact_closedBall y 1)
  obtain ⟨r,pr,hr⟩ := compact.isBounded.subset_ball_lt 0 0
  let b : ContDiffBump (0 : Space) := ⟨r,r+1,pr,lt_add_one r⟩
  let v := fun x => b x * u x
  have cv : ContDiff ℝ n v := (show ContDiff ℝ n (⇑b) from b.contDiff (n := n)).mul cu
  have kv : HasCompactSupport v := b.hasCompactSupport.mul_right
  have d := kg.hasFDerivAt_convolution_right L cv.continuous.locallyIntegrable cg (μ := volume)
  have c : ContDiff ℝ (↑n + 1) (convolution v g L volume) := by
    rw [contDiff_succ_iff_fderiv]
    refine ⟨fun x => (d x).differentiableAt,by simp,?_⟩
    rw [funext fun x => (d x).fderiv]
    exact kv.contDiff_convolution_left (L.precompR Space) (n := n) (by simpa using cv)
      (cg.continuous_fderiv one_ne_zero).locallyIntegrable
  apply c.contDiffAt.congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds y zero_lt_one] with z hz
  rw [convolution_def,convolution_def]
  apply integral_congr_ae
  filter_upwards with x
  change u x * g (z-x) = v x * g (z-x)
  by_cases h : z-x ∈ tsupport g
  · have mem : x ∈ -tsupport g + closedBall y 1 := by
      exact ⟨-(z-x),neg_mem_neg.mpr h,z,ball_subset_closedBall hz,by abel_nf⟩
    rw [show v x = u x by simp [v,b.one_of_mem_closedBall (ball_subset_closedBall (hr mem))]]
  simp [image_eq_zero_of_notMem_tsupport h]

theorem recover_regular_order (l : LocallyIntegrable u volume)
    (cu : ∀ m : ℕ, n = m+1 → ContDiff ℝ m u)
    (cf : ContDiff ℝ n f) (kf : HasCompactSupport f) {R : ℝ} (pR : 0 < R) :
    ContDiff ℝ n (recover u f R) := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  let g := scaled G 0 R
  have cg : ContDiff ℝ 1 g := by
    unfold g scaled
    exact contDiff_const.mul (regular_G.comp
      ((contDiff_const (c := R⁻¹)).smul (contDiff_id.sub contDiff_const)))
  have kg : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
    intro x hx
    rw [mem_closedBall,dist_eq_norm]
    exact le_of_not_gt fun t => hx (scaled_off (fun _ => outside_G) pR t.le)
  have a : ContDiff ℝ n (fun y => ∫ x, u x * scaled G y R x) := by
    have e : (fun y => ∫ x, u x * scaled G y R x) = convolution u g L volume := by
      funext y
      rw [convolution_def]
      apply integral_congr_ae
      filter_upwards with x
      change _ = u x * scaled G 0 R (y-x)
      simp [scaled,G,norm_smul,norm_sub_rev y x]
    rw [e]
    cases n with
    | zero =>
      simpa using (kg.contDiff_convolution_right L l (n := 1) (by simpa using cg)).of_le
        (by norm_num : (0 : WithTop ℕ∞) ≤ (↑(1 : ℕ∞) : WithTop ℕ∞))
    | succ m => simpa using convolution_step (cu m rfl) cg kg
  have b : ContDiff ℝ n (fun y => ∫ x, f x * kernel (x-y)) := by
    have e : (fun y => ∫ x, f x * kernel (x-y)) = convolution f kernel L volume := by
      funext y
      rw [convolution_def]
      apply integral_congr_ae
      filter_upwards with x
      change _ = f x * kernel (y-x)
      rw [kernel,kernel,norm_sub_rev]
    rw [e]
    simpa using kf.contDiff_convolution_left L (n := n) (by simpa using cf) locallyIntegrable_kernel
  have d : ContDiff ℝ n (fun y => ∫ x, f x * atScale y R x) := by
    have e : (fun y => ∫ x, f x * atScale y R x) =
        convolution f (atScale 0 R) L volume := by
      funext y
      rw [convolution_def]
      apply integral_congr_ae
      filter_upwards with x
      change _ = f x * atScale 0 R (y-x)
      simp [atScale,F,norm_smul,norm_sub_rev y x]
    rw [e]
    simpa using kf.contDiff_convolution_left L (n := n) (by simpa using cf)
      (scale_regular 0 R).continuous.locallyIntegrable
  exact (a.sub (b.sub d)).div_const _


/-- An arbitrary finite-order compact source gives a global representative
of the same order. Only one derivative of the regularizing kernel is used. -/
theorem WeakPoisson.global_order (h : WeakPoisson univ u f) (l : LocallyIntegrable u volume)
    (cf : ContDiff ℝ n f) (kf : HasCompactSupport f) :
    ∃ w : Space → ℝ, ContDiff ℝ n w ∧ u =ᵐ[volume] w := by
  induction n with
  | zero =>
    refine ⟨recover u f 1,?_,?_⟩
    · exact recover_regular_order l (fun m hm => by omega) cf kf one_pos
    filter_upwards [h.ae l cf.continuous kf one_pos] with x hx
    exact hx (subset_univ _)
  | succ n ih =>
    obtain ⟨v,cv,eu⟩ := ih (cf.of_le (by exact_mod_cast Nat.le_succ n))
    have hv : WeakPoisson univ v f := by
      intro φ c k s
      rw [← h φ c k s]
      apply integral_congr_ae
      filter_upwards [eu] with x hx
      rw [hx]
    refine ⟨recover v f 1,?_,eu.trans ?_⟩
    · exact recover_regular_order cv.continuous.locallyIntegrable
        (fun m hm => by cases Nat.succ.inj hm; exact cv) cf kf one_pos
    filter_upwards [hv.ae cv.continuous.locallyIntegrable cf.continuous kf one_pos] with x hx
    exact hx (subset_univ _)

end Smooth
end PlasmaLean.Circular.CoilControl.Newtonian
