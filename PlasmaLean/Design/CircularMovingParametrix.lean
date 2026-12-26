/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingPeetre

/-! # Parametrix estimates and regularity of range annihilators -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {L : X →L[ℝ] Y} {P R : Y →L[ℝ] X} {A : X →L[ℝ] X} {K : Y →L[ℝ] Y}

/-- A left parametrix gives a compact-remainder estimate with an explicit constant. -/
theorem left_estimate (left : ∀ x, P (L x) = x - A x) (x : X) :
    ‖x‖ ≤ (‖P‖ + 1) * (‖L x‖ + ‖A x‖) := by
  have e : P (L x) + A x = x := by rw [left,sub_add_cancel]
  calc
    ‖x‖ = ‖P (L x) + A x‖ := by rw [e]
    _ ≤ ‖P‖ * ‖L x‖ + ‖A x‖ :=
      (norm_add_le _ _).trans (add_le_add_left (P.le_opNorm _) _)
    _ ≤ _ := by nlinarith [norm_nonneg (L x),mul_nonneg (norm_nonneg P) (norm_nonneg (A x))]

theorem left_peetre [CompleteSpace X] (left : ∀ x, P (L x) = x - A x)
    (compact : IsCompactOperator A) :
    FiniteDimensional ℝ L.ker ∧ IsClosed (L.range : Set Y) :=
  peetre compact (left_estimate left)

/-- Iterating the defect produces a new parametrix without assuming that the
first defect is itself compact. -/
theorem left_parametrix_pow (left : ∀ x, P (L x) = x - A x) (n : ℕ) :
    ∃ Q : Y →L[ℝ] X, ∀ x, Q (L x) = x - (A^n) x := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨Q,hq⟩ := ih
    refine ⟨P + A.comp Q,fun x => ?_⟩
    rw [add_apply,ContinuousLinearMap.comp_apply,
      left,hq,map_sub,pow_succ',mul_apply_eq_comp]
    abel

theorem left_peetre_pow [CompleteSpace X] (left : ∀ x, P (L x) = x - A x)
    (m : ℕ) (compact : IsCompactOperator (A^m)) :
    FiniteDimensional ℝ L.ker ∧ IsClosed (L.range : Set Y) := by
  obtain ⟨_,h⟩ := left_parametrix_pow left m
  exact left_peetre h compact

/-- The transpose of the right defect fixes every range annihilator. -/
theorem right_annihilator_pow (right : ∀ y, L (R y) = y - K y)
    (ℓ : Y →L[ℝ] ℝ) (van : ∀ y ∈ L.range, ℓ y = 0) (n : ℕ) (y : Y) :
    ℓ y = ℓ ((K^n) y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e := van (L (R ((K^n) y))) ⟨R ((K^n) y),rfl⟩
    rw [right,map_sub] at e
    rw [pow_succ',mul_apply_eq_comp]
    exact ih.trans (sub_eq_zero.mp e)

theorem right_regular (right : ∀ y, L (R y) = y - K y)
    (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (n : ℕ)
    (smooth : ∀ ℓ : Y →L[ℝ] ℝ, ∃ g, ∀ y, ℓ ((K^n) y) = B g y)
    (ℓ : Y →L[ℝ] ℝ) (van : ∀ y ∈ L.range, ℓ y = 0) :
    ∃ g, ∀ y, ℓ y = B g y := by
  obtain ⟨g,hg⟩ := smooth ℓ
  exact ⟨g,fun y => (right_annihilator_pow right ℓ van n y).trans (hg y)⟩

/-- Only the first factor needs a representable transpose. The intervening
space can be a different level of a regularity scale. -/
theorem right_regular_factor (right : ∀ y, L (R y) = y - K y)
    (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (n : ℕ) (J : Y →L[ℝ] Z) (T : Z →L[ℝ] Y)
    (fac : ∀ y, (K^n) y = T (J y))
    (smooth : ∀ ℓ : Z →L[ℝ] ℝ, ∃ g, ∀ y, ℓ (J y) = B g y)
    (ℓ : Y →L[ℝ] ℝ) (van : ∀ y ∈ L.range, ℓ y = 0) :
    ∃ g, ∀ y, ℓ y = B g y := by
  apply right_regular right B n _ ℓ van
  intro f
  obtain ⟨g,hg⟩ := smooth (f.comp T)
  exact ⟨g,fun y => by rw [fac]; exact hg y⟩

end PlasmaLean.Circular.CoilControl
