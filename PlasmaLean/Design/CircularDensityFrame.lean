/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularDensitySign

/-! # Preserved densities give the exact shear equation on invariant graphs -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace InvariantGraph

variable {τ s r : ℝ} {E : Plane → Plane} (g : InvariantGraph τ s r E)

theorem weighted_frame (h : CircleInput τ s r E)
    (D : PreservedDensity (twistStep τ s E)) :
    ∃ ρ : ℝ → ℝ, Continuous ρ ∧ (∀ t, 0 < ρ t) ∧
      (∫ t in (0:ℝ)..2*π, g.shear ρ t) ≠ 0 ∧
      ∀ t, g.linear t (g.normal ρ t) =
        g.shear ρ t • deriv g.X (t+shift τ s r) + g.normal ρ (t+shift τ s r) := by
  have mem (t : ℝ) : g.X t ∈ actionStrip := ⟨trivial,g.interior h.2.2.1 t⟩
  let ρ := D.ρ ∘ g.X
  have pos (t : ℝ) : 0 < ρ t := D.positive _ (mem t)
  have c : Continuous ρ := continuous_iff_continuousAt.mpr fun t =>
    (D.analytic _ (mem t)).continuousAt.comp g.smooth.continuous.continuousAt
  refine ⟨ρ,c,pos,g.mean_shear h ρ c pos,g.frame h ρ pos ?_⟩
  intro t a b
  have rot : twistStep τ s E (g.X t) = g.X (t+shift τ s r) := g.equation t
  have law := D.invariant _ (mem t) (rot.symm ▸ mem (t+shift τ s r))
  rw [rot] at law
  rw [area_det,← mul_assoc]
  exact congrArg (· * area a b) law

end InvariantGraph

end PlasmaLean.Circular.Construction.Flow
