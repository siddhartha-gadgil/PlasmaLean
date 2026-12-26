/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphMixedOrbit

/-! # Strong continuity and differentiation of commuting shifts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Filter Topology
open Set Fields MeasureTheory
open scoped ShapeCoefficient RealInnerProductSpace

open Vacuum Fields.QSRank
namespace AmbientShift

open scoped ContDiff




variable (P : AmbientShift) {U : Set Space} (mu : MeasurableSet U)
    (inv : ∀ t, P.move t '' U = U)

include mu inv

/-- Pulling back a compact test gradient is continuous in energy. -/
theorem pullGradient_test_cont (u : potentials) :
    Tendsto (fun t => P.pullGradient U t (testMap U u)) (𝓝 0) (𝓝 (testMap U u)) := by
  obtain ⟨cu,ku⟩ := test_regularity u
  have kg : HasCompactSupport (gradient u.val) := by
    apply HasCompactSupport.of_support_subset_isCompact (ku.fderiv ℝ).isCompact
    intro x hx
    by_contra h
    exact hx (by simp [_root_.gradient,image_eq_zero_of_notMem_tsupport h])
  have e (w : potentials) :
      ⟪testMap U u,testMap U w⟫ = ∫ x in U, ⟪gradient u.val x,gradient w.val x⟫ := by
    change ⟪(testVector U u).val,(testVector U w).val⟫ = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [testVector_ae U u,testVector_ae U w] with x hu hw
    rw [hu,hw]
  have c := P.translatedLoad_regular mu inv (n := 1) e (by simpa using (gradient_test cu).1) kg
  let I := ContinuousLinearMap.id ℝ (gradientSpace U)
  have ci : ContDiff ℝ (↑(1:ℕ)) (P.translatedOperator I) := by
    rw [show P.translatedOperator I = P.metricOperator U from funext (P.translatedOperator_id mu inv)]
    exact (P.metricOperator_smooth U).of_le (by simp)
  have ii : I.IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  have h := (P.pullGradient_regular mu inv (v := testMap U u) rfl ii ci.contDiffAt
    c.contDiffAt).continuousAt.tendsto
  simpa only [P.pullGradient_zero mu inv,ContinuousLinearMap.id_apply] using h

/-- Strong continuity for arbitrary varying finite-energy gradients at zero. -/
theorem pullGradient_tendsto (G : ℝ → gradientSpace U) (x : gradientSpace U)
    (h : Tendsto G (𝓝[≠] 0) (𝓝 x)) :
    Tendsto (fun t => P.pullGradient U t (G t)) (𝓝[≠] 0) (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε pe
  let C := fun t => Real.sqrt ‖P.metricOperator U (-t)‖
  have c : Continuous C := by
    have d : Continuous (fun t : ℝ => P.metricOperator U (-t)) :=
      (P.metricOperator_smooth U).continuous.comp continuous_neg
    have n : Continuous (fun L : gradientSpace U →L[ℝ] gradientSpace U => ‖L‖) :=
      @continuous_norm (gradientSpace U →L[ℝ] gradientSpace U) _
    exact Real.continuous_sqrt.comp (n.comp d)
  have pos : 0 < C 0 + 1 := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) one_pos
  obtain ⟨u,hu⟩ := (testMap_dense U).exists_dist_lt x (div_pos pe pos)
  let y := testMap U u
  have close : C 0 * ‖x - y‖ + dist y x < ε := by
    rw [dist_comm,dist_eq_norm]
    rw [dist_eq_norm,lt_div_iff₀ pos] at hu
    change ‖x - y‖ * (C 0 + 1) < ε at hu
    linarith
  have lim := ((c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
    (h.sub (tendsto_const_nhds (x := y))).norm).add
    (((P.pullGradient_test_cont mu inv u).mono_left nhdsWithin_le_nhds).dist
      (tendsto_const_nhds (x := x)))
  filter_upwards [lim.eventually (gt_mem_nhds close)] with t ht
  apply lt_of_le_of_lt (dist_triangle _ (P.pullGradient U t y) _) (lt_of_le_of_lt ?_ ht)
  apply add_le_add_left
  rw [dist_eq_norm,← map_sub]
  exact LinearMap.norm_extendOfNorm_apply_le (f := (testMap U).comp (P.pullTest t))
    (testMap_dense U) _ (P.pullTest_bound mu inv t) _

end AmbientShift
end PlasmaLean.Circular.Construction.Flow.Persist
