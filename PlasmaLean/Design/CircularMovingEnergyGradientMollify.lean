/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import PlasmaLean.Design.CircularMovingWeakNeumann

/-! # Passing from compact C² gradient tests to compact C¹ tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields MeasureTheory Metric
open scoped RealInnerProductSpace Convolution Pointwise

private theorem mollify_gradient {f : Space → ℝ} (cf : ContDiff ℝ 1 f)
    (kf : HasCompactSupport f) :
    ∃ (g : ℕ → Space → ℝ) (B : Space → ℝ), MemLp B 2 volume ∧
      (∀ n, ContDiff ℝ 2 (g n) ∧ HasCompactSupport (g n) ∧
        ∀ x, ‖fderiv ℝ (g n) x‖ ≤ B x) ∧
      ∀ x, Tendsto (fun n => fderiv ℝ (g n) x) atTop (𝓝 (fderiv ℝ f x)) := by
  let r (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have pr (n) : 0 < r n := by unfold r; positivity
  let b : ℕ → ContDiffBump (0 : Space) := fun n =>
    ⟨r n / 2,r n,half_pos (pr n),half_lt_self (pr n)⟩
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)
  let g (n : ℕ) := (b n).normed volume ⋆[L,volume] f
  have der (n x) : fderiv ℝ (g n) x =
      ((b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] fderiv ℝ f) x := by
    exact (kf.hasFDerivAt_convolution_right L
      (b n).continuous_normed.locallyIntegrable cf x).fderiv
  have df := cf.continuous_fderiv one_ne_zero
  obtain ⟨C,hC⟩ := (kf.fderiv ℝ).exists_bound_of_continuous df
  let K := closedBall (0 : Space) 1 + tsupport (fderiv ℝ f)
  have cp : IsCompact K := (isCompact_closedBall _ _).add (kf.fderiv ℝ).isCompact
  let B := K.indicator (fun _ => C+C+C)
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using cp.measure_lt_top (μ := volume)⟩
  have ib : MemLp B 2 volume :=
    (memLp_indicator_iff_restrict cp.measurableSet.nullMeasurableSet).mpr (memLp_const _)
  refine ⟨g,B,ib,fun n => ⟨(b n).hasCompactSupport_normed.contDiff_convolution_left L
    (b n).contDiff_normed cf.continuous.locallyIntegrable,
    (b n).hasCompactSupport_normed.convolution L kf,fun x => ?_⟩,fun x => ?_⟩
  · rw [der]
    by_cases h : x ∈ K
    · rw [show B x = C+C+C from indicator_of_mem h _]
      have bd := (b n).dist_normed_convolution_le (μ := volume) (x₀ := x) (ε := C+C)
        df.aestronglyMeasurable fun y _ =>
          (dist_le_norm_add_norm _ _).trans (add_le_add (hC y) (hC x))
      exact (norm_le_norm_sub_add _ (fderiv ℝ f x)).trans
        (add_le_add (by rwa [← dist_eq_norm]) (hC x))
    · rw [show B x = 0 from indicator_of_notMem h _]
      apply le_of_eq
      rw [norm_eq_zero]
      by_contra ne
      apply h
      apply Set.add_subset_add _ (show Function.support (fderiv ℝ f) ⊆ tsupport _ from subset_closure)
        (support_convolution_subset _ ne)
      rw [ContDiffBump.support_normed_eq]
      exact ball_subset_closedBall.trans (closedBall_subset_closedBall (by
        change 1 / (n + 1 : ℝ) ≤ 1
        exact div_le_self zero_le_one (by simp)))
  · simp only [der]
    exact ContDiffBump.convolution_tendsto_right_of_continuous (φ := b)
      tendsto_one_div_add_atTop_nhds_zero_nat df x

theorem compact_test_one {D : Set Space} {z : ShellL2 D}
    (hz : ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∫ x in D, fderiv ℝ φ x (z x)) = 0)
    {f : Space → ℝ} (cf : ContDiff ℝ 1 f) (kf : HasCompactSupport f) :
    (∫ x in D, fderiv ℝ f x (z x)) = 0 := by
  obtain ⟨g,B,ib,hg,lim⟩ := mollify_gradient cf kf
  have bd : Integrable (fun x => B x * ‖z x‖) (volume.restrict D) :=
    (ib.restrict D).integrable_mul (Lp.memLp z).norm
  refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence
    (F := fun n x => fderiv ℝ (g n) x (z x)) _ ?_ bd ?_ ?_)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hz _ (hg n).1 (hg n).2.1).symm))
  · intro n
    have ca : Continuous (fun p : (Space →L[ℝ] ℝ) × Space => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    exact ca.comp_aestronglyMeasurable
      (((hg n).1.continuous_fderiv (by norm_num)).aestronglyMeasurable.prodMk
        (Lp.memLp z).aestronglyMeasurable)
  · intro n
    filter_upwards with x
    exact ((fderiv ℝ (g n) x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((hg n).2.2 x) (norm_nonneg _))
  · filter_upwards with x
    exact ((ContinuousLinearMap.apply ℝ ℝ (z x)).continuous.tendsto _).comp (lim x)

end PlasmaLean.Circular.Construction.Flow.Persist
