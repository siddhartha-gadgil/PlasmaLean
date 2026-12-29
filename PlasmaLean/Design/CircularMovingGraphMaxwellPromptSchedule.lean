/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptDuration

/-! # The switched fields for a prescribed release law -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open MaxwellGroup MaxwellGroup.Kirchhoff
open scoped RealInnerProductSpace ContDiff Interval

namespace Prompt


theorem square_duration (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    shared (μ.restrict (Icc 0 t)) (age t) =
    ∫ s in Icc 0 t, μ.real (Icc 0 s)^2 := by
  let m := μ.restrict (Icc 0 t)
  have i : Integrable (Function.uncurry both) ((m.prod m).prod (volume.restrict (Icc 0 t))) := by
    let S := {p : (ℝ × ℝ) × ℝ | max p.1.1 p.1.2 ≤ p.2}
    have e : Function.uncurry both = S.indicator (fun _ => (1:ℝ)) := by
      ext p
      simp [Function.uncurry,both,S,indicator]
    rw [e]
    exact (integrable_const (1:ℝ)).indicator
      (measurableSet_le (by fun_prop) measurable_snd)
  unfold shared
  calc
    _ = ∫ z, (∫ s in Icc 0 t, both z s) ∂m.prod m := by
      dsimp [m]
      rw [Measure.prod_restrict]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with z hz
      exact (duration hz.1.1 hz.2.1).symm
    _ = _ := by
      rw [integral_integral_swap i]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact released_mass μ hs.2

/-- Electric and magnetic disturbance taken together. -/
def switched (U : State) (μ : Measure ℝ) (t : ℝ) :=
  mixture U (μ.restrict (Icc 0 t)) (age t)

theorem release_schedule {U : State} {D : ℝ}
    (h : reverse U = -U)
    (d : Tendsto (fun t => deficit U t/t) (𝓝[>] 0) (𝓝 D))
    {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (μ : Measure ℝ) [IsFiniteMeasure μ],
      |‖electric (switched U μ t)‖ ^ 2 - D * ∫ s in Icc 0 t, μ.real (Icc 0 s)^2| ≤
        ε*t * μ.real (Icc 0 t)^2 ∧
      |‖induction (switched U μ t)‖ ^ 2 - D * ∫ s in Icc 0 t, μ.real (Icc 0 s)^2| ≤
        ε*t * μ.real (Icc 0 t)^2 := by
  filter_upwards [self_mem_nhdsWithin,mixture_energy (Ω:=ℝ) h d p] with t q b μ _
  simpa only [switched,square_duration,measureReal_restrict_apply_univ] using
    b (μ.restrict (Icc 0 t)) (age t) (age_measurable t) (age_bound (le_of_lt q))

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
