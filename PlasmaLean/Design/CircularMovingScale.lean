/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingAuto

/-! # Choosing a comparison radius for fixed pressure ratios -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric JetData
open scoped ContDiff Interval NNReal

theorem moving_radius {k C r : ℝ} (pk : 0 < k) (pr : 0 < r) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ a b : ℝ, u^2/2 < |a-b| → |a-b| < 3*u^2 →
      let D := √(k*u^3)
      0 < D ∧ D ≤ 1 ∧ |k*u^3| ≤ D^2 ∧ 2*u^2+|a-b| ≤ D ∧
      C*D < r ∧ 2*C*D^2 < r*|a-b| := by
  have h : Continuous (fun u : ℝ => √(k*u^3)) := by fun_prop
  have h' : Continuous (fun u : ℝ => C*√(k*u^3)) := by fun_prop
  have h'' : Continuous (fun u : ℝ => 4*C*k*u) := by fun_prop
  have one : ∀ᶠ u : ℝ in 𝓝 0, √(k*u^3) < 1 :=
    h.continuousAt.eventually (gt_mem_nhds (by norm_num))
  have small : ∀ᶠ u : ℝ in 𝓝 0, C*√(k*u^3) < r :=
    h'.continuousAt.eventually (gt_mem_nhds (by simp [pr]))
  have gap : ∀ᶠ u : ℝ in 𝓝 0, 4*C*k*u < r :=
    h''.continuousAt.eventually (gt_mem_nhds (by simp [pr]))
  filter_upwards [(one.and (small.and gap)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin, (gt_mem_nhds (show (0:ℝ) < k/25 by positivity)).filter_mono
      nhdsWithin_le_nhds] with u e pu tiny
  change 0 < u at pu
  change u < k/25 at tiny
  intro a b lo hi D
  have pos : 0 < k*u^3 := by positivity
  have sq : D^2 = k*u^3 := Real.sq_sqrt pos.le
  refine ⟨Real.sqrt_pos.2 pos,e.1.le,by rw [sq,abs_of_pos pos],?_,e.2.1,?_⟩
  · have hD : 5*u^2 ≤ D := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [sq]
      linarith [mul_lt_mul_of_pos_right tiny (show 0 < u^3 by positivity)]
    linarith
  rw [sq]
  linarith [mul_lt_mul_of_pos_right e.2.2 (show 0 < u^2 by positivity),
    mul_lt_mul_of_pos_left lo pr]

end PlasmaLean.Circular.CoilControl.Newton
