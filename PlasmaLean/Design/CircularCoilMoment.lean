/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCoilCircle
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.Module

/-! # Angular moments of a planar filament -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Real Fields intervalIntegral

theorem ring_zero (u v w : Space) :
    (∫ t in (0:ℝ)..2*π, cross ((-sin t) • u + cos t • v) w) = 0 := by
  simp only [← crossBilinear_apply,map_add,map_smul,add_apply,smul_apply]
  rw [integral_add,intervalIntegral.integral_smul_const,intervalIntegral.integral_smul_const,integral_neg,integral_sin,integral_cos]
  · simp
  all_goals apply Continuous.intervalIntegrable; fun_prop

private theorem expand (u v : Space) (A : Space →L[ℝ] Space) (t : ℝ) :
    cross ((-sin t) • u + cos t • v) (A (-(cos t • u + sin t • v))) =
    (sin t * cos t) • (cross u (A u) - cross v (A v)) +
      sin t ^ 2 • cross u (A v) - cos t ^ 2 • cross v (A u) := by
  simp only [← crossBilinear_apply,map_neg,map_add,map_smul,add_apply,smul_apply]
  module

theorem ring_moment (u v : Space) (A : Space →L[ℝ] Space) :
    (∫ t in (0:ℝ)..2*π, cross ((-sin t) • u + cos t • v)
      (A (-(cos t • u + sin t • v)))) = π • (cross u (A v) - cross v (A u)) := by
  simp_rw [expand]
  rw [integral_sub,integral_add,intervalIntegral.integral_smul_const,intervalIntegral.integral_smul_const,intervalIntegral.integral_smul_const,
    integral_sin_mul_cos₁,integral_sin_sq,integral_cos_sq]
  · simp [smul_sub]
  all_goals apply Continuous.intervalIntegrable; fun_prop

end PlasmaLean.Circular.CoilControl
