/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Circular.Fubini

/-! # Endpoint pairing of a forced variation with the homogeneous orbit -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Control
open Real Rotation

/-- Over a full turn the endpoint determinant is the integral of the
forcing paired with the homogeneous orbit. -/
theorem magnetic_pairing (x y : ℝ) {U V P Q : ℝ → ℝ}
    (h : ∀ t, Driven U V P Q t) (hp : Continuous P) (hq : Continuous Q)
    (hu : U 0 = 0) (hv : V 0 = 0) :
    Y 3 (5/2) omega x y (2*π) * U (2*π) - X 3 (5/2) omega x y (2*π) * V (2*π) =
      ∫ t in (0:ℝ)..2*π, Y 3 (5/2) omega x y t * P t - X 3 (5/2) omega x y t * Q t := by
  have hd (t : ℝ) :
      HasDerivAt (fun z => Y 3 (5/2) omega x y z * U z - X 3 (5/2) omega x y z * V z)
        (Y 3 (5/2) omega x y t * P t - X 3 (5/2) omega x y t * Q t) t := by
    obtain ⟨dU,dV⟩ := h t
    obtain ⟨dx,dy⟩ := fundamental (show omega ≠ 0 by unfold omega; positivity) omega_sq x y t
    convert (dy.mul dU).sub (dx.mul dV) using 1
    ring
  have cy : Continuous (Y 3 (5/2) omega x y) := by
    unfold Y Rotation.u Rotation.v
    fun_prop
  have ci := (cy.mul hp).sub ((continuous_X 3 (5/2) omega x y).mul hq)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (ci.intervalIntegrable 0 (2*π))
  simpa [hu,hv] using he.symm

end PlasmaLean.Circular.Control
