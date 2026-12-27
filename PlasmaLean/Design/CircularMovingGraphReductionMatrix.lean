/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Basic.Real.Star

/-! # Matrix tests for a finite-dimensional reduced quadratic form -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Reduction
open Matrix Module

variable {Y ι : Type*} [AddCommGroup Y] [Module ℝ Y] [Fintype ι] [DecidableEq ι]
  (b : Basis ι ℝ Y) (Q : QuadraticForm ℝ Y)

/-- Each matrix entry uses only three reduced values. -/
theorem matrix_entry (i j : ι) :
    Q.toMatrix b i j = (Q (b i + b j) - Q (b i) - Q (b j))/2 := by
  rw [QuadraticForm.toMatrix,LinearMap.toMatrix₂_apply]
  change QuadraticMap.associatedHom ℝ Q (b i) (b j) = _
  rw [QuadraticMap.associated_apply]
  change (⅟(2:ℝ)) * (Q (b i + b j) - Q (b i) - Q (b j)) = _
  rw [invOf_eq_inv]
  ring

/-- Evaluation in any finite basis agrees with the matrix quadratic form. -/
theorem matrix_repr (y : Y) :
    Q y = b.equivFun y ⬝ᵥ (Q.toMatrix b *ᵥ b.equivFun y) := by
  exact (QuadraticMap.associated_eq_self_apply ℝ Q y).symm.trans
    (LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec b
      (QuadraticMap.associated Q) y y)

/-- The reduced form is nonnegative exactly when its finite matrix is PSD. -/
theorem matrix_psd_iff : (Q.toMatrix b).PosSemidef ↔ ∀ y, 0 ≤ Q y := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm,
    and_iff_right (QuadraticForm.isSymm_toMatrix b Q)]
  simp only [star_trivial]
  constructor
  · intro h y
    rw [matrix_repr b Q y]
    exact h _
  · intro h z
    obtain ⟨y,rfl⟩ := b.equivFun.surjective z
    rw [← matrix_repr]
    exact h y

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Reduction
