/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphNewtonTest
public import PlasmaLean.Design.CircularMovingGraphNewtonLimit

/-! # Local regularity of weak Poisson solutions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newtonian
open Fields Set Filter Topology MeasureTheory Metric
open scoped ENNReal

namespace Smooth
open Fields.QSRank Forms Vacuum
open scoped RealInnerProductSpace

variable {u f : Space → ℝ} {Ω : Set Space}

def WeakPoisson (Ω : Set Space) (u f : Space → ℝ) :=
  ∀ φ : Space → ℝ, ContDiff ℝ 3 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ x, u x * fieldDiv (gradient φ) x) = ∫ x, f x * φ x

def recover (u f : Space → ℝ) (R : ℝ) (y : Space) :=
  ((∫ x, u x * scaled G y R x) - ((∫ x, f x * kernel (x-y)) -
    (∫ x, f x * atScale y R x))) / mass

theorem WeakPoisson.ae (h : WeakPoisson Ω u f) (l : LocallyIntegrable u volume)
    (cf : Continuous f) (kf : HasCompactSupport f) {R : ℝ} (pR : 0 < R) :
    ∀ᵐ y ∂volume, closedBall y R ⊆ Ω → u y = recover u f R y := by
  filter_upwards [scaled_ae regular_G.continuous (fun _ => outside_G) l] with y hy sub
  rw [mass_G] at hy
  have a := hy.const_sub (∫ x, u x * scaled G y R x)
  have b := (potential_limit y cf kf).sub_const (∫ x, f x * atScale y R x)
  have eq : (∫ x, u x * scaled G y R x) - u y * mass =
      (∫ x, f x * kernel (x-y)) - (∫ x, f x * atScale y R x) := by
    apply tendsto_nhds_unique a
    apply b.congr'
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds pR).filter_mono
      nhdsWithin_le_nhds] with r hr le
    change 0 < r at hr
    have s := probe_support y hr le.le
    have k : HasCompactSupport (probe y r R) :=
      (isCompact_closedBall y R).of_isClosed_subset (isClosed_tsupport _) s
    have e := (h _ (probe_regular y r R) k (s.trans sub)).symm
    have i (t : ℝ) : Integrable (fun x => f x * atScale y t x) :=
      (cf.mul (scale_regular y t).continuous).integrable_of_hasCompactSupport kf.mul_right
    have j {s : ℝ} (hs : 0 < s) := scaled_integrable regular_G.continuous (fun _ => outside_G) l y hs
    change (∫ x, f x * atScale y r x) - (∫ x, f x * atScale y R x) = _
    rw [← integral_sub (i r) (i R),← integral_sub (j pR) (j hr)]
    simp only [probe_div] at e
    simp only [probe,Pi.sub_apply,mul_sub] at e
    exact e
  rw [recover,eq_div_iff mass_pos.ne']
  linarith

theorem recover_regular (l : LocallyIntegrable u volume)
    (cf : ContDiff ℝ 1 f) (kf : HasCompactSupport f) {R : ℝ} (pR : 0 < R) :
    ContDiff ℝ 1 (recover u f R) := by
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
  have a : ContDiff ℝ 1 (fun y => ∫ x, u x * scaled G y R x) := by
    have e : (fun y => ∫ x, u x * scaled G y R x) = convolution u g L volume := by
      funext y
      rw [convolution_def]
      apply integral_congr_ae
      filter_upwards with x
      change _ = u x * scaled G 0 R (y-x)
      simp [scaled,G,norm_smul,norm_sub_rev y x]
    rw [e]
    exact kg.contDiff_convolution_right L l (n := 1) (by simpa using cg)
  have b : ContDiff ℝ 1 (fun y => ∫ x, f x * kernel (x-y)) := by
    have e : (fun y => ∫ x, f x * kernel (x-y)) = convolution f kernel L volume := by
      funext y
      rw [convolution_def]
      apply integral_congr_ae
      filter_upwards with x
      change _ = f x * kernel (y-x)
      rw [kernel,kernel,norm_sub_rev]
    rw [e]
    exact kf.contDiff_convolution_left L (n := 1) (by simpa using cf) locallyIntegrable_kernel
  have d : ContDiff ℝ 1 (fun y => ∫ x, f x * atScale y R x) := by
    have e : (fun y => ∫ x, f x * atScale y R x) =
        convolution f (atScale 0 R) L volume := by
      funext y
      rw [convolution_def]
      apply integral_congr_ae
      filter_upwards with x
      change _ = f x * atScale 0 R (y-x)
      simp [atScale,F,norm_smul,norm_sub_rev y x]
    rw [e]
    exact kf.contDiff_convolution_left L (n := 1) (by simpa using cf)
      (scale_regular 0 R).continuous.locallyIntegrable
  exact (a.sub (b.sub d)).div_const _

end Smooth
end PlasmaLean.Circular.CoilControl.Newtonian
