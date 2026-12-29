/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptSlopes

/-! # Equal initial energy slopes of the two forced disturbances -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open MaxwellGroup MaxwellGroup.Kirchhoff
open scoped RealInnerProductSpace ContDiff Interval

namespace Prompt

variable {U : State} {D C : ℝ}

theorem perturbation {V : ℝ → State} (u : reverse U = -U)
    (d : Tendsto (fun t => deficit U t/t) (𝓝[>] 0) (𝓝 D))
    (p : 0 ≤ C) (e : ∀ᶠ t in 𝓝[>] (0:ℝ), ‖V t - free t U‖ ≤ C*t) :
    Tendsto (fun t => ‖electric (V t)‖ ^ 2 / t) (𝓝[>] 0) (𝓝 D) ∧
    Tendsto (fun t => ‖induction (V t) - induction U‖ ^ 2 / t) (𝓝[>] 0) (𝓝 D) := by
  have a : Tendsto (fun t => ‖electric (V t)‖ ^ 2 / t) (𝓝[>] 0) (𝓝 D) := by
    refine compare (electric_slope u d) p ?_
    filter_upwards [e] with t he
    rw [← electric_diff]
    exact (electric_bound _).trans he
  have i : Tendsto (fun t => ‖free t U - U‖ ^ 2 / t) (𝓝[>] 0) (𝓝 (2*D)) := by
    simpa only [increment,mul_div_assoc] using d.const_mul 2
  have b : Tendsto (fun t => ‖V t - U‖ ^ 2 / t) (𝓝[>] 0) (𝓝 (2*D)) := by
    refine compare i p ?_
    filter_upwards [e] with t he
    rwa [sub_sub_sub_cancel_right]
  refine ⟨a,?_⟩
  have c := b.sub a
  rw [show 2*D - D = D by ring] at c
  refine c.congr' (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← sub_div,← partition (V t - U),electric_diff,induction_diff,
    electric_zero u,sub_zero,add_sub_cancel_left]

theorem forced_slope {g : ℝ → State} (u : reverse U = -U)
    (d : Tendsto (fun t => deficit U t/t) (𝓝[>] 0) (𝓝 D))
    (c : Continuous g) :
    Tendsto (fun t => ‖electric (forced U g t)‖ ^ 2 / t) (𝓝[>] 0) (𝓝 D) ∧
    Tendsto (fun t => ‖induction (forced U g t) - induction U‖ ^ 2 / t)
      (𝓝[>] 0) (𝓝 D) := by
  obtain ⟨M,b⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn c.continuousOn
  have p : 0 ≤ M := (norm_nonneg _).trans (b 0 (left_mem_Icc.mpr zero_le_one))
  refine perturbation u d p ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with t pt lt
  have a : 0 ≤ t := le_of_lt pt
  rw [duhamel _ c,add_sub_cancel_left]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=M) ?_).trans_eq
    (by rw [sub_zero,abs_of_nonneg a])
  intro x hx
  rw [(free _).norm_map]
  rw [uIoc_of_le a] at hx
  exact b x ⟨hx.1.le,hx.2.trans (le_of_lt lt)⟩

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
