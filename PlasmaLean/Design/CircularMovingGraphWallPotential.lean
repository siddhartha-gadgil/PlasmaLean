/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallBulk

/-! # Approximating an exact test up to the interface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
variable {B V : Space → Space} {x : Space}

open scoped Convolution

theorem smooth_potential {f : Space → ℝ} (cf : ContDiff ℝ 1 f) (kf : HasCompactSupport f) :
    ∃ u : ℕ → Space → ℝ, (∀ n, ContDiff ℝ 2 (u n)) ∧ ∀ x : Space,
      Tendsto (fun z : ℕ × Space => gradient (u z.1) z.2) (atTop ×ˢ 𝓝 x) (𝓝 (gradient f x)) := by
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
  refine ⟨g,fun n => (b n).hasCompactSupport_normed.contDiff_convolution_left L
    (b n).contDiff_normed cf.continuous.locallyIntegrable,?_⟩
  intro x
  have df := cf.continuous_fderiv one_ne_zero
  have d : Tendsto (fun z : ℕ × Space => fderiv ℝ (g z.1) z.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (fderiv ℝ f x)) := by
    simp only [der]
    exact ContDiffBump.convolution_tendsto_right (φ := fun z : ℕ × Space => b z.1)
      (g := fun _ => fderiv ℝ f) (tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_fst)
      (Eventually.of_forall fun _ => df.aestronglyMeasurable)
      ((df.tendsto x).comp tendsto_snd) tendsto_snd
  exact ((InnerProductSpace.toDual ℝ Space).symm.continuous.tendsto _).comp d

theorem limit_integral {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {K : Set X} (cp : IsCompact K)
    (sub : ∀ᵐ x ∂μ, x ∈ K)
    {F : ℕ → X → ℝ} {f : X → ℝ} (c : ∀ n, Continuous (F n)) (cf : Continuous f)
    (lim : ∀ x, Tendsto (fun z : ℕ × X => F z.1 z.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x))) :
    Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have a : TendstoLocallyUniformly F f atTop := by
    rw [tendstoLocallyUniformly_iff_forall_tendsto]
    intro x
    exact (((cf.tendsto x).comp tendsto_snd).prodMk_nhds (lim x)).mono_right (nhds_le_uniformity _)
  have u := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact cp).mp
    a.tendstoLocallyUniformlyOn
  obtain ⟨C,hc⟩ := cp.exists_bound_of_continuousOn cf.continuousOn
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1+C)
    (Eventually.of_forall fun n => (c n).aestronglyMeasurable) ?_ (integrable_const _) ?_
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp u 1 zero_lt_one] with n hn
    filter_upwards [sub] with x hx
    exact (norm_le_norm_sub_add (F n x) (f x)).trans (add_le_add
      (by rw [← dist_eq_norm,dist_comm]; exact (hn x hx).le) (hc x hx))
  · filter_upwards [sub] with x hx
    exact u.tendsto_at hx

end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
