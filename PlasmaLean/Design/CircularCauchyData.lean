/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCauchySolve


/-! # Local bounds for analytic Cauchy data -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Cauchy

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  {A : U → (U →L[ℂ] V) →L[ℂ] V} {f : U → V} {x : U}

open Filter Topology Metric

private theorem ball_norm {W : Type} [NormedAddCommGroup W] {u v : W}
    (h : dist u v < 1) : ‖u‖ ≤ 1 + ‖v‖ := by
  rw [dist_eq_norm] at h
  linarith [norm_le_norm_sub_add u v]

theorem data_exists (ha : AnalyticAt ℂ A x) (hf : AnalyticAt ℂ f x) :
    ∃ r M, Data A f x r M := by
  let M := 1 + ‖A x‖ + ‖f x‖
  have ea := ha.continuousAt.tendsto.eventually (ball_mem_nhds (A x) zero_lt_one)
  have ef := hf.continuousAt.tendsto.eventually (ball_mem_nhds (f x) zero_lt_one)
  obtain ⟨s,ps,sub⟩ := Metric.mem_nhds_iff.mp
    (ha.eventually_analyticAt.and (hf.eventually_analyticAt.and (ea.and ef)))
  refine ⟨s/2,M,half_pos ps,by unfold M; linarith [norm_nonneg (f x),norm_nonneg (A x)],
    ?_,?_,?_,?_⟩ <;> intro y hy <;> rw [show 2*(s/2) = s by ring] at hy
  · exact (sub hy).1
  · exact (sub hy).2.1
  · have lt : dist (A y) (A x) < 1 := (sub hy).2.2.1
    unfold M
    linarith [ball_norm (u := A y) (v := A x) lt,norm_nonneg (f x)]
  · have lt : dist (f y) (f x) < 1 := (sub hy).2.2.2
    unfold M
    linarith [ball_norm lt,norm_nonneg (A x)]

end PlasmaLean.Circular.Construction.Flow.Cauchy
