/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWeakBump
public import PlasmaLean.Design.CircularMovingGraphRelColumnDescentTransfer

/-! # Local convergence of spatial pairings at fixed time -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open Cone

theorem smear_test {G U : ℕ → Space → ℝ} {u : ℕ → ℝ} (b : ∀ n, Bump (G n) (u n))
    (hu : Tendsto u atTop (𝓝 0)) {ψ : Space → ℝ} (c : Continuous ψ) (k : HasCompactSupport ψ)
    (i : ∀ n, Integrable (U n)) {A : ℝ} (p : ∀ᶠ n in atTop, ∀ᵐ y, ‖U n y‖ ≤ A)
    {V : Space → ℝ} (l : ∀ᵐ y, ψ y ≠ 0 → Tendsto (fun n => U n y) atTop (𝓝 (V y))) :
    Tendsto (fun n => ∫ x, ψ x * ∫ y, G n (y-x) * U n y) atTop (𝓝 (∫ x, ψ x * V x)) := by
  have e (n) := smear_swap (b n) c k (i n)
  simp_rw [e]
  obtain ⟨D,d⟩ := k.exists_bound_of_continuous c
  obtain ⟨R,h⟩ := k.isCompact.exists_bound_of_continuousOn (continuous_id.continuousOn)
  let K := closedBall (0:Space) (R+1)
  have hu' := hu.eventually (gt_mem_nhds zero_lt_one)
  refine tendsto_integral_filter_of_dominated_convergence (K.indicator fun _ => D*A)
    (Eventually.of_forall fun n => ?_) ?_ ?_ ?_
  · rw [smear_eq]
    exact (k.continuous_convolution_right _ (b n).regular.continuous.locallyIntegrable c).aestronglyMeasurable.mul
      (i n).aestronglyMeasurable
  · filter_upwards [p,hu'] with n h₁ h₂
    filter_upwards [h₁] with y hy
    by_cases m : y ∈ K
    · rw [indicator_of_mem m,norm_mul]
      exact mul_le_mul (smear_bound (b n) d y) hy (norm_nonneg _) ((norm_nonneg _).trans (d 0))
    rw [indicator_of_notMem m,smear,integral_eq_zero_of_ae,zero_mul,norm_zero]
    · filter_upwards with x
      change G n (y-x) * ψ x = 0
      by_cases z : ψ x = 0
      · rw [z,mul_zero]
      have a : G n (y-x) = 0 := by
        by_contra j
        apply m
        rw [mem_closedBall_zero_iff]
        have r : ‖x‖ ≤ R := h _ (subset_tsupport _ z)
        linarith [(b n).support _ j,norm_le_norm_sub_add y x]
      rw [a,zero_mul]
  · exact (integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const (C:=D*A) measure_closedBall_lt_top.ne)
  obtain ⟨N,hN⟩ := eventually_atTop.1 p
  filter_upwards [l,ae_all_iff.mpr (fun n => ae_all_iff.mpr (fun hn : N ≤ n => hN n hn))] with y w hy
  by_cases q : ψ y = 0
  · rw [q,zero_mul]
    have d' := smear_limit b hu c y
    rw [q] at d'
    exact d'.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le
      (eventually_atTop.2 ⟨N,fun n hn => hy n hn⟩))
  exact (smear_limit b hu c y).mul (w q)

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
