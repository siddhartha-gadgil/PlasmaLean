/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphLateralLaw

/-! # Lateral flux on a backward light cone -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Lateral
open Metric Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

variable {x : Space} {T v : ℝ} {U G : Space × ℝ → ℝ} {F : Space × ℝ → Space}
  {A : Space → ℝ} {ψ : ℝ → ℝ}

theorem Inputs.limit (r : Inputs x T v U F A G) (hv : v < 1)
    (c : Continuous ψ) (k : HasCompactSupport ψ) (p : ∀ s, 0 ≤ ψ s)
    (z : ∀ s, T ≤ s → ψ s = 0) :
    (∫ q, (1-v)*U q*ψ (q.2 + ‖q.1-x‖) ∂cylinder x T) ≤
      budget x T A G * (∫ t, ψ t) := by
  obtain ⟨M,hM⟩ := k.exists_bound_of_continuous c
  let f (n : ℕ) (q : Space × ℝ) := (1-v)*U q*ψ (q.2 + radius (Cone.cutoff n) x q.1)
  have h : Tendsto (fun n => ∫ q, f n q ∂cylinder x T) atTop
      (𝓝 (∫ q, (1-v)*U q*ψ (q.2 + ‖q.1-x‖) ∂cylinder x T)) := by
    apply tendsto_integral_of_dominated_convergence _ _ ((r.mass.const_mul (1-v)).norm.mul_const M)
    · intro n
      filter_upwards with q
      unfold f
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
    · filter_upwards with q
      have l : Tendsto Cone.cutoff atTop (𝓝 0) := by
        unfold Cone.cutoff
        simpa only [inv_pow] using
          tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (2:ℝ)⁻¹ by norm_num) (by norm_num)
      have j : Tendsto (fun n => radius (Cone.cutoff n) x q.1) atTop (𝓝 ‖q.1-x‖) := by
        have a := (l.add_const (‖q.1-x‖^2)).sqrt
        rw [zero_add,Real.sqrt_sq (norm_nonneg (q.1-x))] at a
        exact a
      exact ((c.tendsto _).comp (j.const_add q.2)).const_mul _
    intro n
    have cr := (radius_smooth (Cone.cutoff_pos n) x).continuous
    exact ((r.mass.const_mul (1-v)).aestronglyMeasurable.mul
      (c.comp (continuous_snd.add (cr.comp continuous_fst))).aestronglyMeasurable)
  exact le_of_tendsto' h fun n => r.rounded hv c (c.integrable_of_hasCompactSupport k)
    p z (Cone.cutoff_pos n)

def shear (x : Space) : (Space × ℝ) ≃ᵐ (Space × ℝ) where
  toFun q := (q.1,q.2-‖q.1-x‖)
  invFun q := (q.1,q.2+‖q.1-x‖)
  left_inv q := by simp
  right_inv q := by simp
  measurable_toFun := measurable_fst.prodMk (measurable_snd.sub (measurable_fst.sub measurable_const).norm)
  measurable_invFun := measurable_fst.prodMk (measurable_snd.add (measurable_fst.sub measurable_const).norm)

theorem shear_preserve (x : Space) : MeasurePreserving (shear x) volume volume :=
  (MeasurePreserving.id (volume : Measure Space)).skew_product
    (g := fun y t => t - ‖y-x‖) (by unfold Function.uncurry; fun_prop)
    (ae_of_all _ fun y => (measurePreserving_sub_right volume ‖y-x‖).map_eq)

def sheet (x : Space) (T : ℝ) (U : Space × ℝ → ℝ) (q : Space × ℝ) :=
  ((closedBall x T ×ˢ Ioc 0 T).indicator U) (shear x q)

theorem sheet_integrable (i : Integrable U (cylinder x T)) :
    Integrable (sheet x T U) := by
  unfold cylinder at i
  rw [Measure.prod_restrict] at i
  exact (shear_preserve x).integrable_comp_of_integrable
    (IntegrableOn.integrable_indicator i (measurableSet_closedBall.prod measurableSet_Ioc))

def side (x : Space) (T : ℝ) (U : Space × ℝ → ℝ) (t : ℝ) :=
  ∫ y, sheet x T U (y,t)

theorem side_eq {t : ℝ} (ht : t ≤ T) :
    side x T U t = ∫ y in ball x t, U (y,t-‖y-x‖) := by
  rw [side,← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards with y
  unfold sheet
  have h : shear x (y,t) ∈ closedBall x T ×ˢ Ioc 0 T ↔ y ∈ ball x t := by
    change y ∈ closedBall x T ∧ t-‖y-x‖ ∈ Ioc 0 T ↔ _
    rw [mem_closedBall,mem_ball,dist_eq_norm,mem_Ioc]
    constructor
    · exact fun h => sub_pos.mp h.2.1
    exact fun h => ⟨h.le.trans ht,sub_pos.mpr h,(sub_le_self _ (norm_nonneg _)).trans ht⟩
  by_cases a : y ∈ ball x t
  · rw [indicator_of_mem (h.mpr a),indicator_of_mem a]; rfl
  rw [indicator_of_notMem (mt h.mp a),indicator_of_notMem a]

end PlasmaLean.Circular.Construction.Flow.Persist.Lateral
