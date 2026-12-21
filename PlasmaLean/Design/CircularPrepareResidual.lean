/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPrepareField

/-! # Residual fields on the fixed neighborhood of the seed -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton

namespace Setup

variable {q : Plan} (u : Setup q)

def evalE : Field := fun t z v => JetData.energy (u.H t z) v
def evalR (ω : ℝ) : Field := fun t z v => JetData.winding ω (u.V t z) v
def evalT (ω : ℝ) : Field := fun t z v => u.evalR ω t z v / v.2.2.1

variable {u} {ω : ℝ}

theorem tube_ne {t : ℂ} {z : Angles} {v : State5} (a : u.tube t z v) : v.2.2.1 ≠ 0 := by
  have near := a.2.2
  simp only [Prod.dist_eq, max_le_iff] at near
  have b := near.2.2.1
  rw [u.J t a.1 z a.2.1] at b
  intro e
  rw [e, dist_zero_left, norm_one] at b
  linarith [q.cap]

private theorem energy_eq (t : ℂ) (z : Angles) (v : State5) :
    u.evalE t z v = v.2.2.2.1 - momentum v * v.2.1 + u.hval t z v := rfl

private theorem winding_eq (t : ℂ) (z : Angles) (v : State5) :
    u.evalR ω t z v = u.vval t z v - (v.2.1 + ω*v.2.2.1) := rfl

theorem Tube.energy_field (h : u.Tube ω) : u.AnalyticField u.evalE := by
  constructor
  · intro t z v a
    simp only [energy_eq, momentum, div_eq_mul_inv]
    apply DifferentiableAt.add _ (h.H.hol t z v a)
    apply DifferentiableAt.sub (by fun_prop)
    apply DifferentiableAt.mul _ (by fun_prop)
    exact DifferentiableAt.mul (by fun_prop) (DifferentiableAt.inv (by fun_prop) (tube_ne a))
  · intro t x y v
    rw [energy_eq, energy_eq, h.H.xa]
    simp [momentum, turn]
  · intro t x y v
    rw [energy_eq, energy_eq, h.H.xu]
  · intro t x y v a rt rv
    have e := h.H.real t x y v a rt rv
    obtain ⟨_,xu,xa,wu,wa⟩ := rv
    simp [energy_eq, momentum, Complex.mul_im, Complex.div_im, xu, xa, wu, wa, e]

theorem Tube.winding_field (h : u.Tube ω) : u.AnalyticField (u.evalR ω) := by
  constructor
  · intro t z v a
    simp only [winding_eq]
    exact (h.V.hol t z v a).sub (by fun_prop)
  · intro t x y v
    rw [winding_eq, winding_eq, h.V.xa]
    simp [turn]
  · intro t x y v
    rw [winding_eq, winding_eq, h.V.xu]
  · intro t x y v a rt rv
    simp [winding_eq, Complex.mul_im, h.V.real t x y v a rt rv, rv.2.1, rv.2.2.1]

theorem Tube.divided_field (h : u.Tube ω) : u.AnalyticField (u.evalT ω) := by
  constructor
  · intro t z v a
    simp only [evalT, div_eq_mul_inv]
    exact (h.winding_field.hol t z v a).mul (DifferentiableAt.inv (by fun_prop) (tube_ne a))
  · intro t x y v
    rw [evalT, evalT, h.winding_field.xa]
    simp [turn]
  · intro t x y v
    rw [evalT, evalT, h.winding_field.xu]
  · intro t x y v a rt rv
    simp [evalT, Complex.div_im, h.winding_field.real t x y v a rt rv, rv.2.2.1]

end Setup
end PlasmaLean.Circular.CoilControl.Newton
