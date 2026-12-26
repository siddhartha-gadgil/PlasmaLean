/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGalerkinEquilibrium

/-! # Derivative tests for the strong Galerkin bound -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology
open scoped RealInnerProductSpace



variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y]

theorem TrialBound.of_derivative
    {A : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {f : X →ₗ[ℝ] ℝ} {P : ℕ → Submodule ℝ X}
    (D : ℕ → X → X) (T : X → Y)
    (stable : ∀ n z, z ∈ P n → D n (D n z) ∈ P n)
    {a b c d e : ℝ} (pa : 0 ≤ a) (pb : 0 ≤ b) (pc : 0 ≤ c)
    (low : ∀ z, (f z)^2 ≤ e * A z z)
    (high : ∀ n z, z ∈ P n → f (D n (D n z)) ≤ d * ‖z‖)
    (coercive : ∀ n z, z ∈ P n →
      ‖z‖^2 ≤ a * A (D n z) (D n z) + b * ‖T z‖^2)
    (comm : ∀ n z, z ∈ P n →
      A (D n z) (D n z) - A (D n (D n z)) z ≤ c * ‖T z‖^2)
    (interp : ∀ k : ℝ, 0 ≤ k → ∃ C : ℝ, 0 ≤ C ∧ ∀ z,
      k * ‖T z‖^2 ≤ ‖z‖^2 / 2 + C * A z z) :
    TrialBound A f P := by
  obtain ⟨C,hC,absorb⟩ := interp (a*c+b) (by positivity)
  refine ⟨Real.sqrt (4*((a*d)^2 + C * |e|)),fun n z hz eq => ?_⟩
  have small : A z z ≤ |e| := by
    have q := low z
    rw [← eq z hz] at q
    by_contra! bad
    nlinarith [le_abs_self e,abs_nonneg e]
  have test := comm n z hz
  rw [eq _ (stable n z hz)] at test
  have t : A (D n z) (D n z) ≤ d * ‖z‖ + c * ‖T z‖^2 := by
    linarith [high n z hz]
  have total : ‖z‖^2 ≤ a*d * ‖z‖ + (a*c+b) * ‖T z‖^2 := by
    nlinarith only [coercive n z hz,mul_le_mul_of_nonneg_left t pa]
  apply Real.le_sqrt_of_sq_le
  nlinarith only [total,absorb z,mul_le_mul_of_nonneg_left small hC,
    sq_nonneg (‖z‖ - 2*(a*d))]

end PlasmaLean.Circular.Construction.Flow.Persist
