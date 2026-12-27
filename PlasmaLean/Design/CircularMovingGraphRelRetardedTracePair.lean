/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTraceRound

/-! # Thin slab control of noncharacteristic kinetic traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Lateral
open Fields MeasureTheory Set Filter Topology Metric Real
open scoped RealInnerProductSpace ContDiff

variable {x : Space} {T v δ h : ℝ} {U G : Space × ℝ → ℝ} {F : Space × ℝ → Space}
  {ψ : ℝ → ℝ}

theorem pairing_side (j : Integrable U (cylinder x T)) (c : Continuous ψ)
    (k : HasCompactSupport ψ) :
    Tendsto (fun n => pairing x T (Cone.cutoff n) U ψ) atTop
      (𝓝 (∫ t, ψ t * side x T U t)) := by
  obtain ⟨M,hM⟩ := k.exists_bound_of_continuous c
  have l : Integrable (fun q => ψ q.2 * sheet x T U q) :=
    (sheet_integrable j).bdd_mul (c.comp continuous_snd).aestronglyMeasurable
      (ae_of_all _ fun q => hM _)
  have id : (∫ t, ψ t * side x T U t) = ∫ q, U q * ψ (q.2 + ‖q.1-x‖) ∂cylinder x T := by
    unfold side
    simp_rw [← integral_const_mul]
    rw [← integral_prod_symm _ l]
    unfold cylinder
    rw [Measure.prod_restrict,← integral_indicator
      (measurableSet_closedBall.prod measurableSet_Ioc)]
    refine Eq.trans ?_ ((shear_preserve x).integral_comp' _)
    apply integral_congr_ae
    filter_upwards with q
    unfold sheet
    by_cases h : shear x q ∈ closedBall x T ×ˢ Ioc 0 T
    · simp only [indicator_of_mem h]
      change ψ q.2 * _ = _ * ψ (q.2-‖q.1-x‖+‖q.1-x‖)
      rw [sub_add_cancel,mul_comm]
    simp [indicator_of_notMem h]
  rw [id]
  unfold pairing
  apply tendsto_integral_of_dominated_convergence _ _ (j.norm.mul_const M)
  · intro n
    filter_upwards with q
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
  · filter_upwards with q
    have t : Tendsto Cone.cutoff atTop (𝓝 0) := by
      unfold Cone.cutoff
      simpa only [inv_pow] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (2:ℝ)⁻¹ by norm_num) (by norm_num)
    have u : Tendsto (fun n => radius (Cone.cutoff n) x q.1) atTop (𝓝 ‖q.1-x‖) := by
      have a := (t.add_const (‖q.1-x‖^2)).sqrt
      rw [zero_add,Real.sqrt_sq (norm_nonneg (q.1-x))] at a
      exact a
    exact ((c.tendsto _).comp (u.const_add q.2)).const_mul _
  exact fun n => (pairing_int j _ c k).aestronglyMeasurable

theorem Inputs.thin_pair (r : Inputs x T v U F 0 G) (ph : 0 < h)
    (c : Continuous ψ) (k : HasCompactSupport ψ) (p : ∀ s, 0 ≤ ψ s)
    (z : ∀ s, T ≤ s → ψ s = 0) :
    (1-v)*h*(∫ t, ψ t * side x T U t) - (1+v)*(∫ t, slab h ψ t * side x T U t) ≤
    h * ∫ t, slab h ψ t * side x T (fun q => |G q|) t := by
  exact le_of_tendsto_of_tendsto'
    (((pairing_side r.mass c k).const_mul _).sub
      ((pairing_side r.mass (slab_cont c h) (slab_compact k ph)).const_mul _))
    ((pairing_side r.error.abs (slab_cont c h) (slab_compact k ph)).const_mul _)
    (fun n => r.thin_round ph c k p z (Cone.cutoff_pos n))

end PlasmaLean.Circular.Construction.Flow.Persist.Lateral
