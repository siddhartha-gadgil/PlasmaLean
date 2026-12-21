/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularNewtonVariation

/-! # Newton residuals on the affine path of first derivatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton

/-- The entries are X, Xᵤ, Xₐ, Wᵤ and Wₐ at a fixed pair of angles. -/
abbrev State5 := ℂ × ℂ × ℂ × ℂ × ℂ

namespace JetData

def base (j : JetData) : State5 := (j.X,j.Xu,j.J,j.Wu,j.P*j.J)

def delta (j : JetData) (d : Step) : State5 :=
  (j.dX d,j.dXu d,j.dJ d,j.dWu d,j.dWa d)

def energy (H : ℂ × ℂ → ℂ) (v : State5) :=
  v.2.2.2.1 - v.2.2.2.2 / v.2.2.1 * v.2.1 + H (v.1,v.2.2.2.2 / v.2.2.1)

def winding (ω : ℂ) (V : ℂ × ℂ → ℂ) (v : State5) :=
  V (v.1,v.2.2.2.2 / v.2.2.1) - (v.2.1 + ω*v.2.2.1)

variable (j : JetData) (d : Step) {H V : ℂ × ℂ → ℂ}

theorem energy_base (h : j.J ≠ 0) (hH : H (j.X,j.P) = j.H) :
    energy H j.base = j.E := by
  simp [base,energy,E,h,hH]

theorem winding_base (h : j.J ≠ 0) (hV : V (j.X,j.P) = j.Hp) :
    winding j.freq V j.base = j.R := by
  simp [base,winding,R,h,hV]

theorem path_derivatives (h : j.J ≠ 0)
    (hH : HasFDerivAt H (gradient j.Hx j.Hp) (j.X,j.P))
    (hV : HasFDerivAt V (gradient j.Hpx j.Hpp) (j.X,j.P)) :
    HasDerivAt (fun z : ℂ => energy H (j.base + z • j.delta d)) (j.dE d) 0 ∧
    HasDerivAt (fun z : ℂ => winding j.freq V (j.base + z • j.delta d)) (j.dR d) 0 :=
  j.error_derivatives d h hH hV

end JetData

end PlasmaLean.Circular.CoilControl.Newton
