/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-! # Hilbert completion for a semibounded quadratic action -/

@[expose] public section
noncomputable section

namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open UniformSpace
open scoped RealInnerProductSpace

variable {X Y : Type} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- The energy norm controls the kinetic embedding. The continuous extension
may have a kernel even after quotienting by vectors of zero energy. -/
structure ShiftCompletion (J : X →ₗ[ℝ] Y) (Q : QuadraticForm ℝ X) (c : ℝ) where
  V : Type
  [normed : NormedAddCommGroup V]
  [hilbert : InnerProductSpace ℝ V]
  [complete : CompleteSpace V]
  i : X →ₗ[ℝ] V
  dense : DenseRange i
  norm_sq : ∀ x, ‖i x‖^2 = Q x + c*‖J x‖^2
  j : V →L[ℝ] Y
  bound : ‖j‖ ≤ 1
  lift : ∀ x, j (i x) = J x

attribute [instance] ShiftCompletion.normed ShiftCompletion.hilbert ShiftCompletion.complete

/-- Completing the shifted seminorm automatically identifies vectors of
zero seminorm. The map to the kinetic space descends by the given lower bound. -/
def shift_completion [CompleteSpace Y] (J : X →ₗ[ℝ] Y) (Q : QuadraticForm ℝ X) (c : ℝ)
    (lower : ∀ x, ‖J x‖^2 ≤ Q x + c*‖J x‖^2) : ShiftCompletion J Q c := by
  let A : X →ₗ[ℝ] X →ₗ[ℝ] ℝ :=
    QuadraticMap.associatedHom ℝ Q + c • (innerₗ Y).compl₁₂ J J
  have a (x y) : A x y = QuadraticMap.associatedHom ℝ Q x y + c * ⟪J x,J y⟫ := rfl
  have s (x y) : A x y = A y x := by
    rw [a,a,QuadraticMap.associated_isSymm ℝ Q x y,real_inner_comm]
  have e (x) : A x x = Q x + c*‖J x‖^2 := by
    rw [a,QuadraticMap.associated_eq_self_apply,real_inner_self_eq_norm_sq]
  let b : PreInnerProductSpace.Core ℝ X :=
    { inner := fun x y => A x y
      conj_inner_symm := fun x y => s y x
      re_inner_nonneg := fun x => (sq_nonneg _).trans ((lower x).trans_eq (e x).symm)
      add_left := fun x y z => by simp
      smul_left := fun x y r => by simp }
  let : SeminormedAddCommGroup X := InnerProductSpace.Core.toSeminormedAddCommGroup (c := b)
  let : InnerProductSpace ℝ X := .ofCore b
  let i := (Completion.toComplₗᵢ : X →ₗᵢ[ℝ] Completion X).toLinearMap
  have dense : DenseRange i := Completion.denseRange_coe
  have sq (x) : ‖i x‖^2 = Q x + c*‖J x‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    exact (Completion.inner_coe (𝕜 := ℝ) x x).trans (e x)
  have bd (x) : ‖J x‖ ≤ 1*‖i x‖ := by
    rw [one_mul]
    exact le_of_sq_le_sq ((lower x).trans_eq (sq x).symm) (norm_nonneg _)
  exact { V := Completion X
          i := i
          dense := dense
          norm_sq := sq
          j := J.extendOfNorm i
          bound := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
            (LinearMap.norm_extendOfNorm_apply_le dense 1 bd)
          lift := LinearMap.extendOfNorm_eq dense ⟨1,bd⟩ }

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
