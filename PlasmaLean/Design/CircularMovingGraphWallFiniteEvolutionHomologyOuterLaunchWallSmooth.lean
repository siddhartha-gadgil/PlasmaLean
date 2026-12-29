/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFiniteMatch

/-! # Wall-supported smoothing of interior tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip

variable {D W : Set Space} {V Y Z : Space → Space} {R : ℝ}


open scoped Convolution Pointwise

theorem smooth_interior {f : Space → Space} (cf : ContDiff ℝ 1 f) (kf : HasCompactSupport f)
    (o : IsOpen W) (h : tsupport f ⊆ W) :
    ∃ u : ℕ → Space → Space, (∀ n, ContDiff ℝ 2 (u n)) ∧
      (∀ᶠ n in atTop, EqOn (u n) 0 Wᶜ) ∧
      (∀ x, Tendsto (fun z : ℕ × Space => u z.1 z.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x))) ∧
      ∀ x, Tendsto (fun z : ℕ × Space => fderiv ℝ (u z.1) z.2)
        (atTop ×ˢ 𝓝 x) (𝓝 (fderiv ℝ f x)) := by
  let r (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have pr (n) : 0 < r n := by unfold r; positivity
  let b : ℕ → ContDiffBump (0 : Space) := fun n =>
    ⟨r n / 2,r n,half_pos (pr n),half_lt_self (pr n)⟩
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E := Space)
  let g (n : ℕ) := (b n).normed volume ⋆[L,volume] f
  have der (n x) : fderiv ℝ (g n) x =
      ((b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] fderiv ℝ f) x := by
    exact (kf.hasFDerivAt_convolution_right L
      (b n).continuous_normed.locallyIntegrable cf x).fderiv
  refine ⟨g,fun n => (b n).hasCompactSupport_normed.contDiff_convolution_left L
    (b n).contDiff_normed cf.continuous.locallyIntegrable,?_,?_,?_⟩
  · obtain ⟨δ,d,e⟩ := IsCompact.exists_thickening_subset_open kf o h
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds d)]
      with n hn x hx
    by_contra v
    have p : x ∈ Function.support (g n) := v
    have w := support_convolution_subset L p
    rw [(b n).support_normed_eq] at w
    obtain ⟨y,hy,z,hz,rfl⟩ := w
    apply hx
    apply e
    rw [mem_thickening_iff]
    refine ⟨z,subset_tsupport _ hz,?_⟩
    rw [dist_eq_norm,add_sub_cancel_right]
    exact lt_trans (by simpa [mem_ball] using hy : ‖y‖ < r n) hn
  · intro x
    exact ContDiffBump.convolution_tendsto_right (φ := fun z : ℕ × Space => b z.1)
        (g := fun _ => f) (tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_fst)
        (Eventually.of_forall fun _ => cf.continuous.aestronglyMeasurable)
        ((cf.continuous.tendsto x).comp tendsto_snd) tendsto_snd
  intro x
  have df := cf.continuous_fderiv one_ne_zero
  simp only [der]
  exact ContDiffBump.convolution_tendsto_right (φ := fun z : ℕ × Space => b z.1)
      (g := fun _ => fderiv ℝ f) (tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_fst)
      (Eventually.of_forall fun _ => df.aestronglyMeasurable)
      ((df.tendsto x).comp tendsto_snd) tendsto_snd


end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
