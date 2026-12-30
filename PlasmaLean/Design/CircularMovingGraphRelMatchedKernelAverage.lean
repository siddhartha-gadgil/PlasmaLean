/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedKernelBound

/-! # Smooth averages against an arbitrary finite measure -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Edge
namespace Mollifier
variable {P : Type} [NormedAddCommGroup P]
  {μ : Measure Space} {f : Space → ℝ}

def average (μ : Measure Space) (f : Space → ℝ) (x : Space) : ℝ :=
  ∫ y, f (x-y) ∂μ

variable [IsFiniteMeasure μ]

theorem integrable_shift {g : Space → P} (c : Continuous g) (k : HasCompactSupport g)
    (x : Space) : Integrable (fun y => g (x-y)) μ := by
  obtain ⟨C,b⟩ := c.bounded_above_of_compact_support k
  exact (integrable_const C).mono'
    ((c.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun y => b (x-y))

theorem smooth_average (c : ContDiff ℝ ∞ f) (k : HasCompactSupport f) :
    ContDiff ℝ ∞ (average μ f) := by
  have e : average μ f =
      convolution (fun _ => (1:ℝ)) f (ContinuousLinearMap.lsmul ℝ ℝ) μ := by
    ext x
    simp [average,convolution]
  rw [e]
  exact k.contDiff_convolution_right _ (integrable_const _).locallyIntegrable c

theorem derivative_average (c : ContDiff ℝ ∞ f) (k : HasCompactSupport f)
    (x : Space) : HasFDerivAt (average μ f) (∫ y, fderiv ℝ f (x-y) ∂μ) x := by
  let F (x y : Space) := f (x-y)
  let D (x y : Space) := fderiv ℝ f (x-y)
  have d := (contDiff_infty_iff_fderiv.mp c).2.continuous
  obtain ⟨C,b⟩ := d.bounded_above_of_compact_support (k.fderiv ℝ)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F:=F) (F':=D)
    (bound:=fun _ => C) univ_mem
    (Eventually.of_forall fun z => (integrable_shift c.continuous k z).aestronglyMeasurable)
    (integrable_shift c.continuous k x)
    (integrable_shift d (k.fderiv ℝ) x).aestronglyMeasurable
    (Eventually.of_forall fun y z _ => b (z-y)) (integrable_const _)
    (Eventually.of_forall fun y z _ => ?_)
  exact ((c.differentiable (by simp) (z-y)).hasFDerivAt.comp z
    ((hasFDerivAt_id (𝕜:=ℝ) z).sub_const y))

omit [IsFiniteMeasure μ] in
theorem compact_chain (k : HasCompactSupport f) (w : List Space) :
    HasCompactSupport (chain f w) := by
  induction w with
  | nil => exact k
  | cons v w ih =>
    exact (ih.fderiv ℝ).comp_left (g:=fun A => A v) rfl

theorem chain_average (c : ContDiff ℝ ∞ f) (k : HasCompactSupport f) (w : List Space) :
    chain (average μ f) w = average μ (chain f w) := by
  induction w with
  | nil => rfl
  | cons v w ih =>
    have d := smooth_chain c w
    have m := compact_chain k w
    funext x
    simp only [chain,ih,(derivative_average (μ:=μ) d m x).fderiv]
    exact ContinuousLinearMap.integral_apply
      (integrable_shift (μ:=μ) (contDiff_infty_iff_fderiv.mp d).2.continuous (m.fderiv ℝ) x) v

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
