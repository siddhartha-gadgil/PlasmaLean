/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapDefs

/-! # Contour shift for a periodic holomorphic function on a strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Complex

/-- The vertical sides of the rectangle cancel by periodicity, for either
sign of the shift. -/
theorem strip_shift {s : ℝ} {f : ℂ → ℂ}
    (hol : ∀ z : ℂ, |z.im| < s → DifferentiableAt ℂ f z)
    (per : ∀ z, f (z + 2 * Real.pi) = f z) {y : ℝ} (hy : |y| < s) :
    (∫ t : ℝ in 0..2*Real.pi, f t) = ∫ t : ℝ in 0..2*Real.pi, f (t + y*Complex.I) := by
  have sides (t : ℝ) : f (2 * Real.pi + t * I) = f (t * I) := by
    rw [add_comm, per]
  have rect := integral_boundary_rect_eq_zero_of_differentiableOn f
    ⟨0,0⟩ ⟨2*Real.pi,y⟩ (by
      intro z hz
      apply (hol z _).differentiableWithinAt
      have mem : z.im ∈ uIcc (0 : ℝ) y := hz.2
      rw [mem_uIcc] at mem
      rw [abs_lt] at hy ⊢
      rcases mem with h | h <;> constructor <;> linarith)
  simpa [sides, sub_eq_zero] using rect

end PlasmaLean.Circular.CoilControl.Newton
