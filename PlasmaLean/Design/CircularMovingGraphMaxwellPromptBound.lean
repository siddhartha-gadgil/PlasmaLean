/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptCoefficient
public import PlasmaLean.Design.CircularMovingGraphMaxwellGroupGauss

/-! # Continuous forcing may be replaced by an essential bound -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open MaxwellGroup MaxwellGroup.Kirchhoff
open scoped RealInnerProductSpace ContDiff Interval

namespace Prompt

theorem bound {g : ℝ → State} {C : ℝ} (U : State) (i : Integrable g)
    (b : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10), ‖g t‖ ≤ C) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ‖forced U g t - free t U‖ ≤ C*t := by
  filter_upwards [short_time] with t ht
  rw [duhamel_int U i.intervalIntegrable,add_sub_cancel_left,
    intervalIntegral.integral_of_le ht.1.le]
  refine (norm_integral_le_of_norm_le_const (C:=C) ?_).trans_eq ?_
  · have j : t ≤ 10 := by linarith [ht.2]
    filter_upwards [ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right j) le_rfl) b] with x hx
    rw [(free _).norm_map]
    exact hx
  rw [measureReal_def,Measure.restrict_apply_univ,← measureReal_def,Real.volume_real_Ioc,
    sub_zero,max_eq_left ht.1.le]

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
