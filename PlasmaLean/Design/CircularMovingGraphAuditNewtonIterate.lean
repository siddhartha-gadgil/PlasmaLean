/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNewtonLimit

/-! # An exact invariant curve, uniformly for arbitrarily small positive twist -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open RotationSeries

namespace NewtonAudit

/-- Convergence of the small-twist Newton correction. The admissible
normalized error and both proximity estimates are uniform in `s`.
The translation identity holds on the complex strip, including all
real parameters. -/
theorem iterate (σ m c w : ℝ) (ps : 0 < σ) (unit : σ ≤ 1) (pm : 1 ≤ m)
    (pc : 0 < c) (pw : 0 < w) :
    ∃ δ L : ℝ, 0 < δ ∧ 1 ≤ L ∧
    ∀ {V : Set Angles} {P : Angles → Angles} {ρ : Angles → ℂ} {X₀ X : ℂ → Angles}
      {Ω b₀ s e : ℝ},
      0 < s → s ≤ 1 → Annulus V P ρ → Scaled V P ρ X₀ Ω b₀ σ m s → Cubic Ω (s*c) →
      w ≤ b₀ → StripCurve X w → Near X X₀ w (σ/2) →
      0 ≤ e → e ≤ δ → (∀ z : ℂ, |z.im| < w → ‖P (X z) - X (z+Ω)‖ ≤ s*e) →
      ∃ Y : ℂ → Angles, StripCurve Y (w/2) ∧ Near Y X (w/2) (L*e) ∧ Near Y X₀ (w/2) σ ∧
        ∀ z : ℂ, |z.im| < w/2 → Y z ∈ V ∧ P (Y z) = Y (z+Ω) := by
  obtain ⟨ε,C,pε,one,step⟩ := scaled_newton σ m c ps unit pm pc
  obtain ⟨d,δ,L,pδ,pl,start⟩ := plan pw ps pε one
  refine ⟨δ,L,pδ,pl,?_⟩
  intro V P ρ X₀ X Ω b₀ s e hs us ann g freq le x near pe he err
  have h := start e pe he
  obtain ⟨F,stage,move⟩ := h.run step hs us ann g freq le x near err
  simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using
    h.limit ps pw g.toUniform le near stage move

end NewtonAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
