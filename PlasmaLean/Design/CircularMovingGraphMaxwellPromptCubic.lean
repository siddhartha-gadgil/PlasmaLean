/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptRampKernel

/-! # The one-third coefficient and the cubic regime -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open MaxwellGroup MaxwellGroup.Kirchhoff
open scoped RealInnerProductSpace ContDiff Interval

namespace Prompt


theorem ramp_limit {U : State} {D : ℝ} (h : reverse U = -U)
    (d : Tendsto (fun t => deficit U t/t) (𝓝[>] 0) (𝓝 D))
    {T : ℝ → ℝ} (p : ∀ᶠ t in 𝓝[>] (0:ℝ), t ≤ T t) :
    Tendsto (fun t => ‖electric (switched U (ramp (T t)) t)‖^2 * (T t)^2 / t^3)
      (𝓝[>] 0) (𝓝 (D/3)) ∧
    Tendsto (fun t => ‖induction (switched U (ramp (T t)) t)‖^2 * (T t)^2 / t^3)
      (𝓝[>] 0) (𝓝 (D/3)) := by
  constructor
  · refine Metric.tendsto_nhds.mpr fun ε z => ?_
    filter_upwards [p,ramp_window h d (half_pos z)] with t q r
    rw [Real.dist_eq]
    exact (r _ q).1.trans_lt (half_lt_self z)
  refine Metric.tendsto_nhds.mpr fun ε z => ?_
  filter_upwards [p,ramp_window h d (half_pos z)] with t q r
  rw [Real.dist_eq]
  exact (r _ q).2.trans_lt (half_lt_self z)

theorem ramp_cubic {U : State} {D T : ℝ} (h : reverse U = -U)
    (d : Tendsto (fun t => deficit U t/t) (𝓝[>] 0) (𝓝 D)) (p : 0 < T) :
    Tendsto (fun t => ‖electric (switched U (ramp T) t)‖^2 / 2 / t^3)
      (𝓝[>] 0) (𝓝 (D/(6*T^2))) ∧
    Tendsto (fun t => ‖induction (switched U (ramp T) t)‖^2 / 2 / t^3)
      (𝓝[>] 0) (𝓝 (D/(6*T^2))) := by
  obtain ⟨e,b⟩ := ramp_limit (T:=fun _ => T) h d
    (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds p))
  rw [show D/(6*T^2) = D/3/(2*T^2) by ring]
  constructor
  · refine (e.div_const (2*T^2)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t pt
    have l : 0 < t := pt
    field_simp
  refine (b.div_const (2*T^2)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t pt
  have l : 0 < t := pt
  field_simp

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
