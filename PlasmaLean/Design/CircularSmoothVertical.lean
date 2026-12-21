/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSmoothSeries

/-! # Uniform control of the truncated series across the imaginary displacement -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

def waveBound (a : ℕ → ℂ) := (∑' i : ℕ, ‖a (i+1)‖) * Real.exp 32

theorem partial_bound {a : ℕ → ℂ} (h : SummableWaves a) (n : ℕ) (z : ℂ)
    (hz : |z.im| ≤ 32*mesh n) : ‖partialWave a n z‖ ≤ waveBound a := by
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun i : ℕ => ‖a (i+1)‖ * Real.exp 32) ?_).trans
    (by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (h.sum_le_tsum _ (fun i _ => norm_nonneg _)) (by positivity))
  intro i hi
  apply harmonicTerm_bound
  have le : ((i+1 : ℕ):ℝ) ≤ (n:ℝ)+1 := by
    exact_mod_cast Nat.succ_le_succ (Finset.mem_range.mp hi).le
  refine (mul_le_mul le hz (abs_nonneg _) (by positivity)).trans_eq ?_
  unfold mesh
  field_simp

theorem partial_vertical {a : ℕ → ℂ} (h : Moment 1 a) (n : ℕ) (z : ℂ)
    (hz : |z.im| ≤ 32*mesh n) :
    ‖partialWave a n z - partialWave a n z.re‖ ≤ waveBound (raised a) * (32*mesh n) := by
  have pos := mesh_pos n
  have mem : z ∈ Metric.closedBall (z.re : ℂ) (32*mesh n) := by
    rw [Metric.mem_closedBall,dist_eq_norm]
    simpa [Complex.norm_def,Complex.normSq_apply,← sq,Real.sqrt_sq_eq_abs] using hz
  have bd (y : ℂ) (hy : y ∈ Metric.closedBall (z.re : ℂ) (32*mesh n)) :
      ‖deriv (partialWave a n) y‖ ≤ waveBound (raised a) := by
    rw [(partial_deriv _ _ _).deriv]
    apply partial_bound h.raised_moment.waves
    rw [Metric.mem_closedBall,dist_eq_norm] at hy
    simpa using (Complex.abs_im_le_norm _).trans hy
  have step := (convex_closedBall (z.re : ℂ) (32*mesh n)).norm_image_sub_le_of_norm_deriv_le
    (fun y _ => (partial_deriv a n y).differentiableAt) bd
    (Metric.mem_closedBall_self (by positivity)) mem
  rw [Metric.mem_closedBall,dist_eq_norm] at mem
  exact step.trans (mul_le_mul_of_nonneg_left mem (by unfold waveBound; positivity))

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
