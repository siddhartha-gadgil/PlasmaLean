/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptParts

/-! # The launch slope survives bounded plasma currents -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open MaxwellGroup MaxwellGroup.Kirchhoff
open scoped RealInnerProductSpace ContDiff Interval

namespace Prompt

variable {U : State} {D C : ℝ}

theorem electric_bound (U : State) : ‖electric U‖ ≤ ‖U‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq (partition U))

/-- Bounded forcing in the energy space does not change the initial
slope of the squared norm of the disturbance. -/
theorem compare {a b : ℝ → State} (h : Tendsto (fun t => ‖b t‖ ^ 2 / t) (𝓝[>] 0) (𝓝 D))
    (p : 0 ≤ C) (e : ∀ᶠ t in 𝓝[>] (0:ℝ), ‖a t - b t‖ ≤ C*t) :
    Tendsto (fun t => ‖a t‖ ^ 2 / t) (𝓝[>] 0) (𝓝 D) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have v : Tendsto (fun t => ‖b t‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have l := h.mul ht
    rw [mul_zero] at l
    refine l.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t pt
    exact div_mul_cancel₀ _ (ne_of_gt pt)
  have w : Tendsto (fun t => ‖b t‖) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using v.sqrt
  have z : Tendsto (fun t => C*(C*t+2*‖b t‖)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,add_zero] using ((ht.const_mul C).add (w.const_mul 2)).const_mul C
  have q : Tendsto (fun t => ‖a t‖ ^ 2 / t - ‖b t‖ ^ 2 / t) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin,e] with t pt he
    have ip : 0 < t := pt
    rw [Real.norm_eq_abs,← sub_div,sq_sub_sq,abs_div,abs_of_pos ip,abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),div_le_iff₀ ip]
    have r := (abs_norm_sub_norm_le (a t) (b t)).trans he
    refine (mul_le_mul (show ‖a t‖ + ‖b t‖ ≤ C*t+2*‖b t‖ by
      linarith [(abs_le.mp r).2]) r (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  simpa only [sub_add_cancel,zero_add] using q.add h

theorem electric_slope (u : reverse U = -U)
    (d : Tendsto (fun t => deficit U t/t) (𝓝[>] 0) (𝓝 D)) :
    Tendsto (fun t => ‖electric (free t U)‖ ^ 2 / t) (𝓝[>] 0) (𝓝 D) := by
  have v : Tendsto (fun t : ℝ => 2*t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)) (a:=0))).const_mul 2
    filter_upwards [self_mem_nhdsWithin] with t pt
    exact mul_pos two_pos pt
  refine (d.comp v).congr' (Eventually.of_forall fun t => ?_)
  simp only [Function.comp_apply,double_time u,div_div]

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
