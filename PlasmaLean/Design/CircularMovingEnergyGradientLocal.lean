/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingEnergyGradientEstimate

/-! # Localizing the potential cutoff away from its zero set -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields MeasureTheory Metric
open CoilControl.SmoothBoundary
open scoped RealInnerProductSpace

variable {D : Set Space} {z : ShellL2 D}

private theorem dir_meas {f : Space → ℝ} (c : ContDiff ℝ 1 f) (z : ShellL2 D) :
    AEStronglyMeasurable (fun x => fderiv ℝ f x (z x)) (volume.restrict D) := by
  have ca : Continuous (fun p : (Space →L[ℝ] ℝ) × Space => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact ca.comp_aestronglyMeasurable
    ((c.continuous_fderiv one_ne_zero).aestronglyMeasurable.prodMk
      (Lp.memLp z).aestronglyMeasurable)

theorem localize_test {u b : Space → ℝ} (cu : ContDiff ℝ 1 u)
    (dec : Tendsto u (cocompact Space) (𝓝 0)) (cb : ContDiff ℝ 1 b) (kb : HasCompactSupport b)
    (hz : ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∫ x in D, fderiv ℝ φ x (z x)) = 0)
    (iu : Integrable (fun x => fderiv ℝ u x (z x)) (volume.restrict D)) :
    (∫ x in D, {x | 0 < (u*u + b*b) x}.indicator
      (fun x => fderiv ℝ u x (z x)) x) = 0 := by
  let s := u*u + b*b
  have cs : ContDiff ℝ 1 s := (cu.mul cu).add (cb.mul cb)
  have eb : Tendsto b (cocompact Space) (𝓝 0) := by
    rw [hasCompactSupport_iff_eventuallyEq,coclosedCompact_eq_cocompact] at kb
    exact tendsto_const_nhds.congr' kb.symm
  have ds : Tendsto s (cocompact Space) (𝓝 0) := by
    simpa only [zero_mul,zero_add] using! (dec.mul dec).add (eb.mul eb)
  let F (n : ℕ) := u * cutoff s n
  have cf (n) : ContDiff ℝ 1 (F n) := cu.mul (cutoff_reg cs n)
  have kf (n) : HasCompactSupport (F n) := (cutoff_compact ds n).mul_left
  have ib : Integrable (fun x => fderiv ℝ b x (z x)) (volume.restrict D) := by
    have mb : MemLp (fderiv ℝ b) 2 volume :=
      (cb.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (kb.fderiv ℝ)
    apply ((mb.restrict D).norm.integrable_mul (Lp.memLp z).norm).mono' (dir_meas cb z)
    filter_upwards with x
    exact (fderiv ℝ b x).le_opNorm _
  obtain ⟨C,hC⟩ := CoilControl.SmoothBoundary.ramp_deriv
  have bound := (((iu.norm.add ib.norm).const_mul 2).const_mul C).add iu.norm
  refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence
    (F := fun n x => fderiv ℝ (F n) x (z x)) _ (fun n => dir_meas (cf n) z) bound ?_ ?_)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
      (compact_test_one hz (cf n) (kf n)).symm))
  · intro n
    filter_upwards with x
    exact truncated_estimate cu cb hC (Nat.cast_nonneg n) x (z x)
  · filter_upwards with x
    refine tendsto_const_nhds.congr' ?_
    by_cases hx : 0 < s x
    · rw [indicator_of_mem (show x ∈ {x | 0 < (u*u + b*b) x} from hx)]
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (cutoff_one cs.continuous hx)]
        with n hn
      have eq : F n =ᶠ[𝓝 x] u := by
        filter_upwards [hn] with y hy
        exact (congrArg (u y * ·) hy).trans (mul_one _)
      rw [eq.fderiv_eq]
    · rw [indicator_of_notMem (show x ∉ {x | 0 < (u*u + b*b) x} from hx)]
      filter_upwards with n
      have lt : (n : ℝ) * s x < 1 :=
        lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (le_of_not_gt hx)) zero_lt_one
      have eq : F n =ᶠ[𝓝 x] fun _ => 0 := by
        have c : Continuous (fun y => (n : ℝ)*s y) := continuous_const.mul cs.continuous
        filter_upwards [c.continuousAt.eventually (gt_mem_nhds lt)] with y hy
        change u y * CoilControl.SmoothBoundary.ramp (n*s y) = 0
        rw [CoilControl.SmoothBoundary.ramp_zero (le_of_lt hy),mul_zero]
      rw [eq.fderiv_eq,fderiv_const_apply,zero_apply]

end PlasmaLean.Circular.Construction.Flow.Persist
