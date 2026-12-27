/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAngleTestUniform

/-! # Angular test convergence -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.AngleTest
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ContDiff RealInnerProductSpace

variable {f : Space → ℝ} {ν : Space → ℝ}

theorem pointwise (c : ContDiff ℝ 2 f) (x : Space) {r : ℝ} (pr : 0 ≤ r) :
    Tendsto (operator f x r) (𝓝[>] 0) (𝓝 (r * lap f x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε pe
  filter_upwards [uniform c (isCompact_singleton (x := x)) (show 0 < r+1 by positivity)
    (half_pos pe)] with h a
  rw [Real.dist_eq]
  exact (a x (mem_singleton x) r ⟨pr,by linarith⟩).trans_lt (half_lt_self pe)

theorem op_meas (c : ContDiff ℝ 2 f) (m : Measurable ν) (h) :
    Measurable (fun x => operator f x (ν x) h) := by
  have a : Measurable (fun x => angularStep (ν x) h) := by unfold angularStep; fun_prop
  simp_rw [axes]
  apply Finset.measurable_fun_sum
  intro i _
  have u := (curve_smooth c i).continuous.measurable
  have v : Measurable (fun x => curve f i x (angularStep (ν x) h)) :=
    u.comp (measurable_id.prodMk a)
  have w : Measurable (fun x => curve f i x (-angularStep (ν x) h)) :=
    u.comp (measurable_id.prodMk a.neg)
  have z : Measurable (fun x => curve f i x 0) := u.comp (measurable_id.prodMk measurable_const)
  exact ((v.add w).sub (measurable_const.mul z)).div_const _

theorem lap_cont (c : ContDiff ℝ 2 f) : Continuous (lap f) := by
  unfold lap
  exact continuous_finsetSum _ fun i _ => (joint_second c i).comp
    (continuous_id.prodMk continuous_const)

theorem majorant (P M : ℝ) :
    IntegrableOn (fun x : Space => M / ‖x‖^2) (ball 0 P) := by
  apply (integrableOn_fun_norm_addHaar volume (f := fun y => M/y^2)).mpr
  simp only [Space,finrank_euclideanSpace_fin,smul_eq_mul]
  norm_num
  apply (integrableOn_congr_fun (g := fun _ => M) _ measurableSet_Ioo).mpr
    (integrableOn_const measure_Ioo_lt_top.ne)
  intro y hy
  exact mul_div_cancel₀ _ (pow_ne_zero _ hy.1.ne')

def Rate (P M : ℝ) (ν : Space → ℝ) : Prop :=
  Measurable ν ∧ ∀ x ∈ ball (0:Space) P, x ≠ 0 → 0 ≤ ν x ∧ ν x ≤ M / ‖x‖^3

variable {P M : ℝ}

theorem domination (c : ContDiff ℝ 2 f) (q : Rate P M ν) :
    ∃ A : ℝ, ∀ x ∈ ball (0:Space) P, x ≠ 0 →
      |ν x * lap f x| ≤ A / ‖x‖^2 ∧
      ∀ h : ℝ, 0 < h → |operator f x (ν x) h| ≤ A / ‖x‖^2 := by
  obtain ⟨C,b,u⟩ := bounded c P
  refine ⟨C*M,fun x hx nx => ?_⟩
  obtain ⟨p,r⟩ := q.2 x hx nx
  have a (h : ℝ) (ph : 0 < h) : |operator f x (ν x) h| ≤ C*M/‖x‖^2 := by
    refine (u x (mem_ball_zero_iff.mp hx).le _ _ p ph).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r b)
      (norm_nonneg _)).trans_eq ?_
    have := norm_pos_iff.mpr nx
    field_simp
  exact ⟨le_of_tendsto (pointwise c x p).abs (eventually_of_mem self_mem_nhdsWithin a),a⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.AngleTest
