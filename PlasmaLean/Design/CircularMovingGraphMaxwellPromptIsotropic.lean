/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptRadial

/-! # An isotropic measurement recovers both jump integrals -/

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

open Real
variable {U : State} {B : Space → Space} {A : ℝ → Space → Space} {i o : Face}

theorem Data.response_limit (d : Data U B i o) (a : Tests A)
    (l : i.Traces A) (r : o.Traces A) :
    Tendsto (fun t => response U B (A t) t / t)
      (𝓝[>] 0) (𝓝 ((i.area + o.area)/2)) := by
  obtain ⟨D,h⟩ := d.rate_bound a
  have v : Tendsto (fun t =>
      ∫ θ : Ray, rate B (A t) t θ + rate B (A t) t (-θ) ∂sphereLaw)
      (𝓝[>] 0) (𝓝 (∫ θ, 2*(o.loss θ + i.loss θ) ∂sphereLaw)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      (integrable_const (D+D)) (ae_of_all _ (d.rate_limit a l r))
    · filter_upwards [short_time] with t ht
      have z := rate_int ((a.smooth t ht.1).of_le (by simp)) (a.compact t ht.1) d.mem t
      have q := Measure.measurePreserving_neg sphereLaw
      exact (z.add ((q.integrable_comp_emb measurableEmbedding_neg).mpr z)).aestronglyMeasurable
    filter_upwards [short_time] with t ht
    filter_upwards with θ
    exact (norm_add_le _ _).trans (add_le_add (h t ht θ) (h t ht (-θ)))
  have w := v.const_mul (1/(8*π))
  rw [integral_const_mul,integral_add o.average.1 i.average.1,o.average.2,i.average.2,
    show 1/(8*π) * (2*(2*π*o.area+2*π*i.area)) = (i.area+o.area)/2 by
      have e := pi_pos
      field_simp
      ring] at w
  refine w.congr' ?_
  filter_upwards [short_time] with t ht
  exact (response_rate d.sol d.state d.mem (a.smooth t ht.1) (a.compact t ht.1) ht.1).symm

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
