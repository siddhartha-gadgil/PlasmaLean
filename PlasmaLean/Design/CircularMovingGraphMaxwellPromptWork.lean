/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptSource

/-! # Work of a bounded current at a purely magnetic launch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open MaxwellGroup MaxwellGroup.Kirchhoff
open scoped RealInnerProductSpace ContDiff Interval

namespace Prompt


theorem orthogonal {U V : State} (h : reverse U = -U) (e : reverse V = V) :
    inner ℂ U V = 0 := by
  have a := reverse_pair U V
  rw [h,e,inner_neg_left] at a
  linear_combination -a/2

/-- Electric volume currents uniformly bounded in the energy space
do no first-order work at a magnetic launch. -/
theorem no_work {U : State} (m : reverse U = -U)
    {g : ℝ → State} (i : Integrable g)
    (e : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 10), reverse (g s) = g s)
    {C : ℝ} (p : 0 ≤ C) (b : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 10), ‖g s‖ ≤ C) :
    Tendsto (fun t => (‖forced U g t‖ ^ 2 - ‖U‖ ^ 2) / t) (𝓝[>] 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε h
  have a : Continuous (fun s => 2 * (‖forced U g s - U‖ * C)) :=
    continuous_const.mul (((forced_local_cont U i.locallyIntegrable).sub
      continuous_const).norm.mul continuous_const)
  obtain ⟨δ,k,j⟩ := Metric.continuousAt_iff.mp (a.continuousAt (x:=0)) _ (half_pos h)
  filter_upwards [short_time,eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds k)]
    with t ht lt
  have le : t ≤ 10 := by linarith [ht.2]
  have r : volume.restrict (Ioc (0:ℝ) t) ≤ volume.restrict (Ioc (0:ℝ) 10) :=
    Measure.restrict_mono (Ioc_subset_Ioc_right le) le_rfl
  rw [dist_zero_right,norm_div,Real.norm_of_nonneg ht.1.le,energy_int U i.intervalIntegrable,
    intervalIntegral.integral_of_le ht.1.le]
  refine lt_of_le_of_lt ((div_le_iff₀ ht.1).mpr ?_) (half_lt_self h)
  refine (norm_integral_le_of_norm_le_const (C:=ε/2) ?_).trans_eq ?_
  · filter_upwards [ae_mono r b,ae_mono r e,ae_restrict_mem measurableSet_Ioc]
      with s b₀ e₀ hs
    have l := j (x:=s) (by rw [dist_zero_right,Real.norm_of_nonneg hs.1.le]; exact hs.2.trans_lt lt)
    rw [initial,sub_self,norm_zero,zero_mul,mul_zero,dist_zero_right,
      Real.norm_of_nonneg (by positivity)] at l
    have z : inner ℂ (forced U g s) (g s) = inner ℂ (forced U g s - U) (g s) := by
      rw [inner_sub_left,orthogonal m e₀,sub_zero]
    rw [z,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),Real.norm_eq_abs]
    exact le_trans (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left b₀ (norm_nonneg _))))
      two_pos.le) l.le
  rw [measureReal_def,Measure.restrict_apply_univ,← measureReal_def,Real.volume_real_Ioc,
    sub_zero,max_eq_left ht.1.le]


end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
