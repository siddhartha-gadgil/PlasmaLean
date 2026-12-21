/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStackFredholm

/-! # Symmetry and the augmented shape kernel -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl

/-- A representable functional annihilating the two shape variations and
the longitude variation is represented by a shape in the kernel. -/
theorem kernel_pair {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →L[ℝ] Y) (P : ℝ →L[ℝ] Y) (B : X → Y → ℝ)
    (symm : ∀ x z, B x (L z) = B z (L x))
    (sep : ∀ y, (∀ x, B x y = 0) → y = 0)
    {ℓ : Y →L[ℝ] ℝ} (van : ∀ y ∈ (L.coprod P).range, ℓ y = 0)
    {g : X} (rep : ∀ y, ℓ y = B g y) : L g = 0 ∧ ℓ (P 1) = 0 := by
  constructor
  · apply sep
    intro x
    rw [symm, ← rep]
    exact van _ ⟨(x,0),by simp⟩
  · exact van _ ⟨(0,1),by simp⟩

end PlasmaLean.Circular.CoilControl
