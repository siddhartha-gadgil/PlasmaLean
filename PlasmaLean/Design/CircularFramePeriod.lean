/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularFrameGeometry


/-! # Periodicity of the moving frame and graph corrections -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open Real PlasmaLean.Circular.CoilControl.Newton

structure Periods (P : Angles → Angles) (X : ℂ → Angles) (q : Angles → ℂ) : Prop where
  curve : ∀ z, X (z+2*π) = X z + ((2*π,0):Angles)
  ret : ∀ a, P (a+((2*π,0):Angles)) = P a + ((2*π,0):Angles)
  density : Function.Periodic q ((2*π,0):Angles)

namespace Periods
variable {P : Angles → Angles} {X : ℂ → Angles} {q : Angles → ℂ} (h : Periods P X q)
include h

theorem tangent_per (z : ℂ) : deriv X (z+2*π) = deriv X z := by
  rw [deriv,deriv,← fderiv_comp_add_right,funext h.curve,fderiv_add_const]

theorem jac_per (z : ℂ) : jac P X (z+2*π) = jac P X z := by
  unfold jac
  rw [h.curve,← fderiv_comp_add_right,funext h.ret,fderiv_add_const]

theorem moving_per (z : ℂ) : moving X q (z+2*π) = moving X q z := by
  unfold moving
  rw [h.tangent_per,h.curve,h.density]

theorem forcing_per (Ω : ℝ) (z : ℂ) : forcing P X q Ω (z+2*π) = forcing P X q Ω z := by
  unfold forcing residual
  rw [add_right_comm z _ (Ω:ℂ),h.tangent_per,h.curve,h.density,h.curve,h.ret,
    add_sub_add_right_eq_sub]

theorem torsion_per (Ω : ℝ) (z : ℂ) : torsion P X q Ω (z+2*π) = torsion P X q Ω z := by
  unfold torsion
  rw [h.jac_per,h.tangent_per,h.curve,h.density,add_right_comm z _ (Ω:ℂ),h.tangent_per]

theorem updated {ξ η : ℂ → ℂ} (px : ∀ z, ξ (z+2*π) = ξ z) (py : ∀ z, η (z+2*π) = η z) :
    Periods P (update X (moving X q) ξ η) q := by
  refine ⟨?_,h.ret,h.density⟩
  intro z
  unfold update
  rw [h.curve,h.moving_per,px,py,add_right_comm]

end Periods
end PlasmaLean.Circular.Construction.Flow.RotationSeries
