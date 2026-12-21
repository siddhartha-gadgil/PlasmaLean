/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularFrameGeometry

/-! # Real traces in the moving frame -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open PlasmaLean.Circular.CoilControl.Newton

def RealPair (a : Angles) := a.1.im = 0 ∧ a.2.im = 0

theorem RealPair.embed {a : Angles} (h : RealPair a) : a = embedPoint (a.1.re,a.2.re) := by
  apply Prod.ext <;> apply Complex.ext <;> simp [embedPoint,h.1,h.2]

structure Reality (P : Angles → Angles) (X : ℂ → Angles) (q : Angles → ℂ) : Prop where
  curve : ∀ t : ℝ, RealPair (X t)
  tangent : ∀ t : ℝ, RealPair (deriv X t)
  ret : ∀ t : ℝ, RealPair (P (X t))
  density : ∀ t : ℝ, (q (X t)).im = 0
  vertical : ∀ t : ℝ, RealPair (jac P X t (0,1))

variable {P : Angles → Angles} {X : ℂ → Angles} {q : Angles → ℂ}

theorem Reality.forcing_real (h : Reality P X q) (Ω : ℝ) (t : ℝ) :
    RealPair (forcing P X q Ω t) := by
  have ht : RealPair (deriv X (t + (Ω : ℂ))) := by simpa using h.tangent (t+Ω)
  have hx : RealPair (X (t + (Ω : ℂ))) := by simpa using h.curve (t+Ω)
  have hq : (q (X (t + (Ω : ℂ)))).im = 0 := by simpa using h.density (t+Ω)
  simp [RealPair,forcing,components,residual,Complex.mul_im,Complex.div_im,ht.1,ht.2,
    hx.1,hx.2,hq,(h.ret t).1,(h.ret t).2]

theorem Reality.torsion_real (h : Reality P X q) (Ω : ℝ) : RealLine (torsion P X q Ω) := by
  intro t
  have ht : RealPair (deriv X (t + (Ω : ℂ))) := by simpa using h.tangent (t+Ω)
  have eq : transverse (deriv X t) (q (X t)) =
      (q (X t)/(deriv X t).1) • ((0,1) : Angles) := by simp [transverse]
  rw [torsion,eq,map_smul]
  simp [Complex.mul_im,Complex.div_im,ht.1,(h.tangent t).1,(h.vertical t).1,h.density t]

theorem Reality.update_real (h : Reality P X q) {ξ η : ℂ → ℂ}
    (rx : RealLine ξ) (ry : RealLine η) (t : ℝ) :
    RealPair (update X (moving X q) ξ η t) := by
  simp [RealPair,update,moving,basis_apply,Complex.mul_im,Complex.div_im,rx t,ry t,
    (h.curve t).1,(h.curve t).2,(h.tangent t).1,(h.tangent t).2,h.density t]

end PlasmaLean.Circular.Construction.Flow.RotationSeries
