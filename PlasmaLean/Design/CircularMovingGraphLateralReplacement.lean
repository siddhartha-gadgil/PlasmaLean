/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphLateralAngular

/-! # Lateral flux on a backward light cone -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Lateral
open Metric Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

theorem plane_int {g : ℝ × ℝ → ℝ} {M : ℝ} (m : Measurable g)
    (b : ∀ p, ‖g p‖ ≤ M) (x t) : Integrable (plane g x t) := by
  apply (integrable_indicator_iff measurableSet_ball).mpr
  have i : IntegrableOn (fun _ : Space => M) (ball x t) volume :=
    integrableOn_const (measure_ball_lt_top (μ := volume) (x := x) (r := t)).ne
  refine i.mono' ?_ (ae_of_all _ fun y => b _)
  · exact (m.comp (show Measurable (fun y : Space => (t-‖y-x‖,y 2)) by
      fun_prop)).aestronglyMeasurable

theorem replacement {g : ℝ × ℝ → ℝ} {x : Space} {t T R : ℝ}
    (i : Integrable (plane g x t)) (ht : t ≤ T) (hz : |x 2|+t ≤ R)
    (p : 0 ≤ T) (ig : IntegrableOn g (Icc 0 T ×ˢ Icc (-R) R)) :
    (∫ y in ball x t, g (t-‖y-x‖,y 2)) ≤
      2*π*T*∫ q in Icc 0 T ×ˢ Icc (-R) R, |g q| := by
  have j := band_int ht hz ig
  rw [slices x t g i,mul_assoc (2*π) T]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h : (∫ w : ℝ, ∫ s in Ioo 0 (t-|w|), (t-s)*g (s,w+x 2)) =
      ∫ q, band g t (x 2) q := by
    refine Eq.trans ?_ (integral_prod_symm _ j).symm
    rw [← integral_add_right_eq_self (fun u => ∫ s, band g t (x 2) (s,u)) (x 2)]
    apply integral_congr_ae
    filter_upwards with w
    simp only [band,add_sub_cancel_right]
    rw [integral_indicator measurableSet_Ioo]
  rw [h,← integral_indicator (measurableSet_Icc.prod measurableSet_Icc),← integral_const_mul]
  apply integral_mono j ((IntegrableOn.integrable_indicator ig.abs (measurableSet_Icc.prod
    measurableSet_Icc)).const_mul T)
  intro q
  dsimp only
  unfold band
  by_cases a : q.1 ∈ Ioo 0 (t-|q.2-x 2|)
  · have l := le_abs_self (q.2-x 2)
    have k := neg_le_abs (q.2-x 2)
    have u : q.1 < t := a.2.trans_le (sub_le_self _ (abs_nonneg _))
    have w : q ∈ Icc 0 T ×ˢ Icc (-R) R := by
      refine ⟨⟨a.1.le,u.le.trans ht⟩,?_⟩
      constructor <;> linarith [a.1,a.2,le_abs_self (x 2),neg_le_abs (x 2)]
    rw [indicator_of_mem a,indicator_of_mem w]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (sub_nonneg.mpr u.le)).trans
      (mul_le_mul_of_nonneg_right ((sub_le_self _ a.1.le).trans ht) (abs_nonneg _))
  rw [indicator_of_notMem a]
  exact mul_nonneg p (indicator_nonneg (fun _ _ => abs_nonneg _) _)

end PlasmaLean.Circular.Construction.Flow.Persist.Lateral
