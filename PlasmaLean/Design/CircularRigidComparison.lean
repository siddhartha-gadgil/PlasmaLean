/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRigidPhase
public import PlasmaLean.Design.CircularRigidOrbit

/-! # Two angular observations identify an irrational invariant curve -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

/-- The finite-regularity curve need not itself be a graph. -/
structure Comparison (P : Plane → Plane) (Z : ℝ → Plane) (Ω : ℝ) where
  Y : ℝ → Plane
  analytic : AnalyticOnNhd ℝ Y univ
  period : Function.Periodic Y (2*π)
  invariant : ∀ t, P (Y t) = Y (t+Ω)
  X : ℝ → ℝ
  H : ℝ → ℝ
  cx : Continuous X
  ch : Continuous H
  mono : StrictMono H
  px : ∀ t, X (t+2*π) = X t+2*π
  ph : ∀ t, H (t+2*π) = H t+2*π
  identify : ∀ a b, X a = H b → X (a+Ω) = H (b+Ω) → Z a = Y b

namespace Comparison
variable {P : Plane → Plane} {Z : ℝ → Plane} {Ω : ℝ}
    (c : Comparison P Z Ω) (irr : Irrational (Ω/(2*π))) (cz : Continuous Z)
    (per : Function.Periodic Z (2*π)) (inv : ∀ x, P (Z x) = Z (x+Ω))

include c irr cz per inv

theorem translated : ∃ δ : ℝ, ∀ x, Z x = c.Y (x+δ) := by
  obtain ⟨a,b,u,v⟩ := phase_coincides c.cx c.ch c.mono c.px c.ph Ω
  have step := orbit_equal irr cz c.analytic.continuous per c.period inv c.invariant
    (c.identify a b u v)
  refine ⟨b-a,fun x => ?_⟩
  simpa only [show a+(x-a) = x by ring,show b+(x-a) = x+(b-a) by ring] using step (x-a)

theorem upgrade : AnalyticOnNhd ℝ Z univ := by
  obtain ⟨δ,eq⟩ := c.translated irr cz per inv
  rw [funext eq]
  intro x _
  exact (c.analytic _ (mem_univ (x+δ))).comp (f := fun x => x+δ)
    (analyticAt_id.add analyticAt_const)

end Comparison

end PlasmaLean.Circular.Construction.Flow
