/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularLiftSelection

/-! # Periods of the full lifted state -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton

open Real

/-- Constant changes in the value of a translated function disappear from
its derivative, including at points where the derivative defaults to zero. -/
theorem affine_period_deriv {f : Angular} {v : Angles} {c : ℂ}
    (per : ∀ z, f (z+v) = f z + c) (z : Angles) :
    fderiv ℂ f (z+v) = fderiv ℂ f z := by
  rw [← fderiv_comp_add_right, funext per, fderiv_add_const]

theorem Labels.Smooth.periods {s : ℝ} {g : Labels} (sm : g.Smooth s) (a u : ℂ) :
    g.state (a+2*π,u) = g.state (a,u) + (2*(π:ℂ),0,0,0,0) ∧
    g.state (a,u+2*π) = g.state (a,u) := by
  have xa := affine_period_deriv (f := g.X) (v := (2*π,0)) (c := 2*π)
    (fun ⟨x,y⟩ => by simpa using sm.xa x y) (a,u)
  have wa := affine_period_deriv (f := g.W) (v := (2*π,0)) (c := 2*π*g.b)
    (fun ⟨x,y⟩ => by simpa using sm.wa x y) (a,u)
  have xu := affine_period_deriv (f := g.X) (v := (0,2*π)) (c := 0)
    (fun ⟨x,y⟩ => by simpa using sm.xu x y) (a,u)
  have wu := affine_period_deriv (f := g.W) (v := (0,2*π)) (c := 2*π*g.c)
    (fun ⟨x,y⟩ => by simpa using sm.wu x y) (a,u)
  simp only [Prod.mk_add_mk, add_zero] at xa wa xu wu
  simp [Labels.state, readState, sm.xa, sm.xu, xa, wa, xu, wu]

end PlasmaLean.Circular.CoilControl.Newton
