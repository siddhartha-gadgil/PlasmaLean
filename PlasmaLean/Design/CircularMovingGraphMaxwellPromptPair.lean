/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptTrace
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptAverage

/-! # The two traces give a surface integral for each antipodal pair -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open MaxwellGroup MaxwellGroup.Kirchhoff
open scoped RealInnerProductSpace ContDiff Interval

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace
open PolynomialField Vacuum Design.RationalStellarator Stress
open CoilControl.Newton Sheet
namespace Prompt

namespace Face

variable {A : ℝ → Space → Space} {b : Face}

theorem face_limit (a : Tests A) (j : b.Traces A) {s : ℝ} (p : 0 < s) (θ : Ray) :
    Tendsto (fun t => single b.F b.grad A t s θ + single b.F b.grad A t s (-θ))
      (𝓝[>] 0) (𝓝 (b.loss θ)) := by
  obtain ⟨D,_,e⟩ := b.sample_control a
  have v : Tendsto (fun t =>
      ∫ q, b.sample A t s θ q + b.sample A t s (-θ) q ∂cellMeasure)
      (𝓝[>] 0) (𝓝 (b.loss θ)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      (integrable_const (D + D)) (ae_of_all _ (pointwise j p θ))
    · filter_upwards [short_time] with t ht
      exact ((e t ht s θ).1.add (e t ht s (-θ)).1).aestronglyMeasurable
    filter_upwards [short_time] with t ht
    filter_upwards [(e t ht s θ).2,(e t ht s (-θ)).2] with q h₁ h₂
    exact (norm_add_le _ _).trans (add_le_add h₁ h₂)
  refine v.congr' ?_
  filter_upwards [short_time] with t ht
  exact integral_add (e t ht s θ).1 (e t ht s (-θ)).1

theorem face_bound (b : Face) (a : Tests A) :
    ∃ D : ℝ, ∀ t ∈ Ioc (0:ℝ) 1, ∀ s θ, ‖single b.F b.grad A t s θ‖ ≤ D := by
  obtain ⟨D,_,e⟩ := b.sample_control a
  exact ⟨D * cellMeasure.real univ,fun t ht s θ =>
    norm_integral_le_of_norm_le_const (e t ht s θ).2⟩

end Face

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
