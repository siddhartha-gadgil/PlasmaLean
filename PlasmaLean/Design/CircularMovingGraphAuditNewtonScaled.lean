/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNewton

/-! # Uniform Newton correction with a vanishing twist and cubic small divisors -/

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

/-- All choices of twist scale and return map follow the choice of constants.
The strip loss is four times `d` and the measured defect is `s * e`. -/
def Step (σ m c ε C : ℝ) : Prop :=
  ∀ {V : Set Angles} {P : Angles → Angles} {ρ : Angles → ℂ} {X₀ X : ℂ → Angles}
    {Ω b₀ b s d e : ℝ},
    0 < s → s ≤ 1 → Annulus V P ρ → Scaled V P ρ X₀ Ω b₀ σ m s → Cubic Ω (s*c) →
    b ≤ b₀ → StripCurve X b → Near X X₀ b σ → 0 < d → d ≤ 1 → d < b/4 →
    0 ≤ e → e ≤ ε*d^9 → (∀ z : ℂ, |z.im| < b → ‖P (X z) - X (z+Ω)‖ ≤ s*e) →
    ∃ Y : ℂ → Angles, StripCurve Y (b-4*d) ∧ Near Y X₀ (b-4*d) (2*σ) ∧
      ∀ z : ℂ, |z.im| < b-4*d → Y z ∈ V ∧
        ‖Y z - X z‖ ≤ C*e/d^8 ∧ ‖deriv Y z - deriv X z‖ ≤ C*e/d^9 ∧
        ‖P (Y z) - Y (z+Ω)‖ ≤ C*s*e^2/d^16

/-- The small-twist Newton lemma. Each cohomological solve uses the same scale
`s*c` as the input to the frame. Only the defect of the output retains `s`. -/
theorem scaled_newton (σ m c : ℝ) (ps : 0 < σ) (unit : σ ≤ 1) (pm : 1 ≤ m) (pc : 0 < c) :
    ∃ ε C : ℝ, 0 < ε ∧ 1 ≤ C ∧ Step σ m c ε C := by
  have h := constant_one m c
  refine ⟨σ/(2*constant m c)/10000,100000000*constant m c,by positivity,by linarith,?_⟩
  intro V P ρ X₀ X Ω b₀ b s d e hs us a g freq le x near p u w pe sm err
  have pa : 0 < cubicRadius d := by unfold cubicRadius; positivity
  have ra : cubicRadius d ≤ d := by unfold cubicRadius; nlinarith
  have tw := g.small X b (by linarith) le x near
  have tiny : e ≤ σ/(2*constant m c)*((cubicRadius d)^4*d) :=
    sm.trans (le_of_eq (by unfold cubicRadius; ring))
  obtain ⟨Y,y,close,bd⟩ := a.correction ps unit pm pc hs us pa ra g.toUniform tw
    (freq.inversion (mul_pos hs pc) p u) le x near p u w pe tiny err
  refine ⟨Y,y,close,?_⟩
  intro z hz
  obtain ⟨mem,mv,sl,res⟩ := bd z hz
  have change : constant m c*e/(cubicRadius d)^4 ≤ 100000000*constant m c*e/d^8 := by
    rw [show constant m c*e/(cubicRadius d)^4 = 10000*constant m c*e/d^8 by
      unfold cubicRadius; ring]
    gcongr
    norm_num
  refine ⟨mem,mv.trans change,sl.trans ?_,res.trans (le_of_eq ?_)⟩
  · rw [show (9:ℕ) = 8+1 by rfl,pow_succ d 8,← div_div]
    exact div_le_div_of_nonneg_right change p.le
  · unfold cubicRadius
    ring

end NewtonAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
