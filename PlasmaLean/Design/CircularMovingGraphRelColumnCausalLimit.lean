/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnCausalDelay
public import TauCeti.MeasureTheory.Function.Lp.Translation

/-! # Causal time smoothing of traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Causal
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open scoped Convolution
open scoped RealInnerProductSpace ContDiff

variable {T x κ : ℝ} {f D : ℝ → ℝ}

theorem delay_limit (i : Integrable f) :
    Tendsto (fun κ => ∫ t, ‖delay f κ t - f t‖) (𝓝[>] 0) (𝓝 0) := by
  have j : Tendsto (fun y => ∫ t, ‖f (t-y) - f t‖) (𝓝 (0:ℝ)) (𝓝 0) := by
    simpa only [sub_zero] using i.tendsto_integral_norm_translate_sub
      (show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from tendsto_id)
  refine tendsto_order.mpr ⟨fun y hy => Eventually.of_forall fun _ =>
    hy.trans_le (integral_nonneg fun _ => norm_nonneg _),fun y hy => ?_⟩
  obtain ⟨d,pd,w⟩ := Metric.mem_nhds_iff.mp (j.eventually (gt_mem_nhds (half_pos hy)))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos pd))] with κ h g
  change 0 < κ at h
  change κ < d/2 at g
  have b : Integrable (bump κ : ℝ → ℝ) :=
    (bump_smooth κ).continuous.integrable_of_hasCompactSupport (bump_compact h)
  refine lt_of_le_of_lt ((delay_bound i h).trans
    (integral_mono_of_nonneg ?_ (b.mul_const (y/2)) ?_)) ?_
  rotate_left 2
  · rw [integral_mul_const,bump_integral h,one_mul]; linarith
  · exact ae_of_all _ fun u => mul_nonneg (bump_nonneg h _) (integral_nonneg fun _ => norm_nonneg _)
  filter_upwards with u
  by_cases a : κ ≤ ‖u‖
  · simp [bump_off h a]
  have l : u+κ ∈ ball (0:ℝ) d := mem_ball_zero_iff.mpr ((norm_add_le _ _).trans_lt
    (by rw [Real.norm_of_nonneg h.le]; linarith))
  exact mul_le_mul_of_nonneg_left (le_of_lt (w l)) (bump_nonneg h _)

theorem recover (i : IntegrableOn f (Ioc 0 T)) (x : ℝ) :
    Tendsto (fun κ => ∫ t in Ioc 0 T, ‖smooth T x f κ t - f t‖) (𝓝[>] 0) (𝓝 0) := by
  let F := (Ioc 0 T).indicator (fun t => f t-x)
  have g : Integrable F := (show IntegrableOn (fun t => f t-x) (Ioc 0 T) from
    i.sub (show IntegrableOn (fun _ => x) (Ioc 0 T) from integrableOn_const measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (delay_limit g)
    (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with κ p
  have m : Integrable (fun t => delay F κ t - F t) := by
    simp_rw [delay_difference g (show 0 < κ from p)]
    exact (joint_int g p).integral_prod_right
  refine le_trans (le_of_eq ?_) (setIntegral_le_integral m.norm
    (ae_of_all _ fun _ => norm_nonneg _) (s:=Ioc 0 T))
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  dsimp only
  rw [smooth_split i p x ht.2]
  have e : smooth T 0 (fun s => f s-x) κ t = delay F κ t := by rw [smooth,extend_zero]; rfl
  rw [e,show F t = f t-x from indicator_of_mem ht _]
  congr 1
  ring

theorem rate_limit (j : Trace T x f D) :
    Tendsto (fun κ => ∫ t in Ioc 0 T, ‖deriv (smooth T x f κ) t - D t‖) (𝓝[>] 0) (𝓝 0) := by
  apply (recover j.rate 0).congr'
  filter_upwards [self_mem_nhdsWithin] with κ p
  exact setIntegral_congr_fun measurableSet_Ioc (fun _ h => by rw [derivative j p h.2])

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Causal
