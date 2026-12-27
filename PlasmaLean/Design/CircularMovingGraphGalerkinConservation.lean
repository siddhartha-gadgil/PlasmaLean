/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Conservation and inertia growth for weak Galerkin trajectories -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open scoped RealInnerProductSpace

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (J : X →ₗ[ℝ] Y) (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    {u v a : ℝ → X}

/-- Time derivative of the kinetic norm of the position. -/
theorem galerkin_mass (du : ∀ t, HasDerivAt u (v t) t) (t : ℝ) :
    HasDerivAt (fun s => ‖J (u s)‖^2) (2 * ⟪J (u t),J (v t)⟫) t :=
  (J.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (du t)).norm_sq

/-- Cauchy–Schwarz bounds the absolute growth of squared displacement. -/
theorem galerkin_mass_abs (du : ∀ t, HasDerivAt u (v t) t) (t : ℝ) :
    |deriv (fun s => ‖J (u s)‖^2) t| ≤ 2 * Real.sqrt (‖J (u t)‖^2 * ‖J (v t)‖^2) := by
  rw [(galerkin_mass J du t).deriv, abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
    ← mul_pow, Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)

theorem galerkin_mass_bound (du : ∀ t, HasDerivAt u (v t) t) (t : ℝ) :
    deriv (fun s => ‖J (u s)‖^2) t ≤ 2 * Real.sqrt (‖J (u t)‖^2 * ‖J (v t)‖^2) :=
  (le_abs_self _).trans (galerkin_mass_abs J du t)

/-- Differentiate both entries of the potential form before using symmetry. -/
theorem galerkin_potential (du : ∀ t, HasDerivAt u (v t) t) (t : ℝ) :
    HasDerivAt (fun s => B (u s) (u s)) (B (v t) (u t) + B (u t) (v t)) t := by
  let C : X →L[ℝ] X →L[ℝ] ℝ :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp B).toContinuousLinearMap
  exact (C.hasFDerivAt.comp_hasDerivAt t (du t)).clm_apply (du t)

theorem galerkin_continuous (du : ∀ t, HasDerivAt u (v t) t)
    (dv : ∀ t, HasDerivAt v (a t) t) :
    Continuous (fun t => ‖J (u t)‖^2) ∧ Continuous (fun t => ‖J (v t)‖^2) ∧
      Continuous (fun t => B (u t) (u t)) :=
  ⟨continuous_iff_continuousAt.mpr fun t => (galerkin_mass J du t).continuousAt,
    continuous_iff_continuousAt.mpr fun t => (galerkin_mass J dv t).continuousAt,
    continuous_iff_continuousAt.mpr fun t => (galerkin_potential B du t).continuousAt⟩

/-- Testing the weak acceleration equation against the velocity conserves
kinetic plus potential energy even when the potential is indefinite. -/
theorem galerkin_conservation (symm : ∀ x y, B x y = B y x)
    (du : ∀ t, HasDerivAt u (v t) t) (dv : ∀ t, HasDerivAt v (a t) t)
    (weak : ∀ t y, ⟪J (a t),J y⟫ = - B (u t) y) (t : ℝ) :
    ‖J (v t)‖^2 + B (u t) (u t) = ‖J (v 0)‖^2 + B (u 0) (u 0) := by
  have d (s) : HasDerivAt (fun r => ‖J (v r)‖^2 + B (u r) (u r)) 0 s := by
    have e := (galerkin_mass J dv s).add (galerkin_potential B du s)
    rw [real_inner_comm,weak,symm (v s) (u s)] at e
    convert e using 1
    ring
  exact is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) t 0

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
