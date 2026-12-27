/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTangentialStack
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! # Extension of the curl identities to compact C² vector tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter

open Topology Metric

open CurvedFace

open CoilControl.SmoothBoundary

open scoped ContDiff


open Frequency CoilControl PhaseData


open scoped RealInnerProductSpace

namespace GraphMetric
open AmbientShift

open ShapeDerivative

variable {U : Set Space} {A : Space → Space} {i o : CurvedFace} {m n s : ℕ} {v : gradientSpace U}
    {h k : Label}

open scoped Pointwise Convolution

private theorem mollify_vector {f : Space → Space} (cf : ContDiff ℝ 2 f)
    (kf : HasCompactSupport f) :
    ∃ (g : ℕ → Space → Space) (B : Space → ℝ) (M : ℝ), MemLp B 2 volume ∧
      (∀ n, ContDiff ℝ ∞ (g n) ∧ HasCompactSupport (g n) ∧
        (∀ x, ‖g n x‖ ≤ M) ∧ ∀ x, ‖fderiv ℝ (g n) x‖ ≤ B x) ∧
      (∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))) ∧
      ∀ x, Tendsto (fun n => fderiv ℝ (g n) x) atTop (𝓝 (fderiv ℝ f x)) := by
  obtain ⟨D,hD⟩ := kf.exists_bound_of_continuous cf.continuous
  let r (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have pr (n) : 0 < r n := by unfold r; positivity
  let b : ℕ → ContDiffBump (0 : Space) := fun n =>
    ⟨r n / 2,r n,half_pos (pr n),half_lt_self (pr n)⟩
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E := Space)
  let g (n : ℕ) := (b n).normed volume ⋆[L,volume] f
  have der (n x) : fderiv ℝ (g n) x =
      ((b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] fderiv ℝ f) x := by
    exact (kf.hasFDerivAt_convolution_right L
      (b n).continuous_normed.locallyIntegrable (cf.of_le (by norm_num)) x).fderiv
  have df := cf.continuous_fderiv (by norm_num)
  obtain ⟨C,hC⟩ := (kf.fderiv ℝ).exists_bound_of_continuous df
  let K := closedBall (0 : Space) 1 + tsupport (fderiv ℝ f)
  have cp : IsCompact K := (isCompact_closedBall _ _).add (kf.fderiv ℝ).isCompact
  let B := K.indicator (fun _ => C+C+C)
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using cp.measure_lt_top (μ := volume)⟩
  have ib : MemLp B 2 volume :=
    (memLp_indicator_iff_restrict cp.measurableSet.nullMeasurableSet).mpr (memLp_const _)
  refine ⟨g,B,D+D+D,ib,fun n => ⟨(b n).hasCompactSupport_normed.contDiff_convolution_left L
    (b n).contDiff_normed cf.continuous.locallyIntegrable,
    (b n).hasCompactSupport_normed.convolution L kf,fun x => ?_,fun x => ?_⟩,
    ContDiffBump.convolution_tendsto_right_of_continuous (φ := b)
      tendsto_one_div_add_atTop_nhds_zero_nat cf.continuous,fun x => ?_⟩
  · have bd := (b n).dist_normed_convolution_le (μ := volume) (x₀ := x) (ε := D+D)
      cf.continuous.aestronglyMeasurable fun y _ =>
        (dist_le_norm_add_norm _ _).trans (add_le_add (hD y) (hD x))
    exact (norm_le_norm_sub_add _ (f x)).trans
      (add_le_add (by rwa [← dist_eq_norm]) (hD x))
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


private theorem curl_limit (v : gradientSpace U) {g : ℕ → Space → Space} {B : Space → ℝ}
    (ib : MemLp B 2 volume) (cg : ∀ n, ContDiff ℝ ∞ (g n))
    (bd : ∀ n x, ‖fderiv ℝ (g n) x‖ ≤ B x)
    (lim : ∀ x, Tendsto (fun n => fderiv ℝ (g n) x) atTop (𝓝 (fderiv ℝ A x))) :
    Tendsto (fun n => ∫ x in U, ⟪fieldCurl (g n) x,v.val x⟫) atTop
      (𝓝 (∫ x in U, ⟪fieldCurl A x,v.val x⟫)) := by
  have d : Integrable (fun x => ‖curlCLM‖ * (B x * ‖v.val x‖)) (volume.restrict U) :=
    ((ib.restrict U).integrable_mul (Lp.memLp v.val).norm).const_mul _
  simp only [fieldCurl, Forms.curlOp_eq_curl, Fields.curl]
  refine tendsto_integral_of_dominated_convergence _ ?_ d ?_ ?_
  · intro n
    exact (curlCLM.continuous.comp ((cg n).continuous_fderiv (by simp))).aestronglyMeasurable.inner
      (Lp.memLp v.val).aestronglyMeasurable
  · intro n
    filter_upwards with x
    rw [← mul_assoc]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((curlCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_left (bd n x) (norm_nonneg _)))
      (norm_nonneg _))
  · filter_upwards with x
    exact ((curlCLM.continuous.tendsto _).comp (lim x)).inner tendsto_const_nhds

private theorem pair_limit (J : BoundaryCurrent m i) {g : ℕ → Space → Space} {M : ℝ}
    (cg : ∀ n, ContDiff ℝ ∞ (g n)) (bd : ∀ n x, ‖g n x‖ ≤ M)
    (lim : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (A x))) :
    Tendsto (fun n => J.pair (g n)) atTop (𝓝 (J.pair A)) := by
  have cm : Continuous i.toTestFace.map := continuous_iff_continuousAt.mpr fun q =>
    (i.ak q trivial).continuousAt
  unfold BoundaryCurrent.pair
  refine tendsto_integral_of_dominated_convergence (fun q => M * ‖J.J q‖) ?_
    (cell_integrable (continuous_const.mul J.smooth.continuous.norm)) ?_ ?_
  · intro n
    exact (((cg n).continuous.comp cm).inner J.smooth.continuous).aestronglyMeasurable
  · intro n
    filter_upwards with q
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (bd n _) (norm_nonneg _))
  · filter_upwards with q
    exact (lim _).inner tendsto_const_nhds

/-- Exterior currents against twice differentiable tests. -/
theorem BoundaryCurrent.Represents.exterior_two {v : gradientSpace (core i.R i.z)ᶜ}
    {J : BoundaryCurrent m i} (r : J.Represents v)
    (oi : i.Outward (core i.R i.z)) (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z)))
    {A : Space → Space} (ca : ContDiff ℝ 2 A) (ka : HasCompactSupport A) :
    (∫ x in (core i.R i.z)ᶜ, ⟪fieldCurl A x,v.val x⟫) = J.pair A := by
  obtain ⟨g,B,M,ib,hg,lim,der⟩ := mollify_vector ca ka
  have vol := curl_limit v ib (fun n => (hg n).1) (fun n => (hg n).2.2.2) der
  have surf := pair_limit J (fun n => (hg n).1) (fun n => (hg n).2.2.1) lim
  exact tendsto_nhds_unique vol (surf.congr' (Eventually.of_forall fun n =>
    (r.exterior oi axis ci (hg n).1 (hg n).2.1).symm))

/-- Four oriented surface currents represent the three volume gradients
against all compactly supported C² vector tests. -/
theorem angular_currents_two
    (a : gradientSpace (core i.R i.z)) (b : gradientSpace (core o.R o.z \ core i.R i.z))
    (c : gradientSpace (core o.R o.z)ᶜ)
    (ra : Angular n a) (rb : Angular n b) (rc : Angular n c)
    (hm : m+4 ≤ s) (hn : s+1 ≤ n)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z) :
    ∃ (J₁ J₂ : BoundaryCurrent m i) (J₃ J₄ : BoundaryCurrent m o),
      ∀ A : Space → Space, ContDiff ℝ 2 A → HasCompactSupport A →
        (∫ x in core i.R i.z, ⟪fieldCurl A x,a.val x⟫) = -J₁.pair A ∧
        (∫ x in core o.R o.z \ core i.R i.z, ⟪fieldCurl A x,b.val x⟫) =
          J₂.pair A - J₃.pair A ∧
        (∫ x in (core o.R o.z)ᶜ, ⟪fieldCurl A x,c.val x⟫) = J₄.pair A := by
  obtain ⟨J₁,J₂,J₃,J₄,resp⟩ := angular_currents a b c ra rb rc hm hn oi oo axis ci co nest
  refine ⟨J₁,J₂,J₃,J₄,fun A ca ka => ?_⟩
  obtain ⟨g,B,M,ib,hg,lim,der⟩ := mollify_vector ca ka
  have eq (n) := resp (g n) (hg n).1 (hg n).2.1
  have surf {j : CurvedFace} (J : BoundaryCurrent m j) :=
    pair_limit J (fun n => (hg n).1) (fun n => (hg n).2.2.1) lim
  have vol {U : Set Space} (v : gradientSpace U) :=
    curl_limit v ib (fun n => (hg n).1) (fun n => (hg n).2.2.2) der
  exact ⟨tendsto_nhds_unique (vol a)
      ((surf J₁).neg.congr' (Eventually.of_forall fun n => (eq n).1.symm)),
    tendsto_nhds_unique (vol b)
      (((surf J₂).sub (surf J₃)).congr' (Eventually.of_forall fun n => (eq n).2.1.symm)),
    tendsto_nhds_unique (vol c)
      ((surf J₄).congr' (Eventually.of_forall fun n => (eq n).2.2.symm))⟩

/-- Four oriented surface currents represent the three volume gradients
against all compactly supported C² vector tests. -/
theorem WeakShape.boundary_currents_two (w : WeakShape n i o h k) (hm : m+4 ≤ s) (hn : s+1 ≤ n)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z) :
    ∃ (J₁ J₂ : BoundaryCurrent m i) (J₃ J₄ : BoundaryCurrent m o),
      ∀ A : Space → Space, ContDiff ℝ 2 A → HasCompactSupport A →
        (∫ x in core i.R i.z, ⟪fieldCurl A x,w.innerSide.val x⟫) = -J₁.pair A ∧
        (∫ x in core o.R o.z \ core i.R i.z, ⟪fieldCurl A x,w.shell.val x⟫) =
          J₂.pair A - J₃.pair A ∧
        (∫ x in (core o.R o.z)ᶜ, ⟪fieldCurl A x,w.outside.val x⟫) = J₄.pair A := by
  exact angular_currents_two w.innerSide w.shell w.outside w.innerData.angular w.shellData.angular w.outerData.angular
    hm hn oi oo axis ci co nest

end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
