/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingDerivativeTest
public import PlasmaLean.Design.CircularMovingPressureInterpolation
public import PlasmaLean.Design.CircularMovingDoubleCommutator

/-! # Sufficient estimates for the derivative tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology
open scoped RealInnerProductSpace



variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace X]


/-- All constants are independent of the trial dimension. -/
def DerivativeBounds (A : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ)
    (T : X →L[ℝ] Y) (P : ℕ → Submodule ℝ X) : Prop :=
  ∃ (D : ℕ → X → X) (a b c : ℝ), 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
    (∀ n z, z ∈ P n → D n (D n z) ∈ P n) ∧
    (∀ n z, z ∈ P n → ‖z‖^2 ≤ a * A (D n z) (D n z) + b * ‖T z‖^2) ∧
    (∀ n z, z ∈ P n → A (D n z) (D n z) - A (D n (D n z)) z ≤ c * ‖T z‖^2) ∧
    ∀ y, ∃ d : ℝ, ∀ n z, z ∈ P n → B (D n (D n z)) y ≤ d * ‖z‖

theorem DerivativeBounds.trial {A : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ}
    {T : X →L[ℝ] Y} {P : ℕ → Submodule ℝ X} (est : DerivativeBounds A B T P)
    (symm : ∀ x z, A x z = A z x) (pos : ∀ x, x ≠ 0 → 0 < A x x)
    (ca : ∀ x, Continuous (A x)) (cb : ∀ x, Continuous (B x))
    (sep : ∀ y, (∀ x, B x y = 0) → y = 0)
    (compact : IsCompactOperator T) (mass : ∀ x z, B x (T z) = B z (T x))
    (load : ∀ y, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, (B x y)^2 ≤ C * A x x)
    (y : Y) : TrialBound A (B.flip y) P := by
  obtain ⟨D,a,b,c,pa,pb,pc,stable,coercive,comm,test⟩ := est
  obtain ⟨d,high⟩ := test y
  obtain ⟨e,_,low⟩ := load y
  exact TrialBound.of_derivative D T stable pa pb pc low high coercive comm
    (pressure_interpolation A B symm pos ca cb sep T compact mass load)

theorem mode_error {ι : Type*} [Fintype ι] (A : ι → ι → ℝ) (symm : ∀ k l, A k l = A l k)
    (d z w : ι → ℝ) (pos : ∀ k, 0 < w k) {C : ℝ} (pc : 0 ≤ C)
    (row : ∀ k, (∑ l, |A k l| * (d k-d l)^2 / (w k*w l)) ≤ 2*C)
    {t : ℝ} (wt : (∑ k, (w k*z k)^2) ≤ t^2) :
    modePair A (d*z) (d*z) - modePair A (d^2*z) z ≤ C * t^2 := by
  have h := double_commutator_bound A symm d z w pos row
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  exact (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_left wt pc))

end PlasmaLean.Circular.Construction.Flow.Persist
