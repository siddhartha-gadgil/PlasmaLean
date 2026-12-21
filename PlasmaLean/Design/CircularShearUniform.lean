/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularShearTube

/-! # One choice of shear constant simultaneously for all trial curves -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

variable {P : Angles → Angles} {X : ℂ → Angles} {q : Angles → ℂ} {Ω b M : ℝ}
variable {τ s r : ℝ} {E : Plane → Plane}

theorem uniform_shear (g : InvariantGraph τ s r E) (input : CircleInput τ s r E)
    (agree : ∀ x : Plane, x.2 ∈ Icc 1 5 → P (embedPoint x) = embedPoint (twistStep τ s E x))
    (pos : ∀ x : Plane, x.2 ∈ Ioo 1 5 → 0 < (q (embedPoint x)).re ∧ (q (embedPoint x)).im = 0)
    (hm : 1 ≤ M) :
    ∃ K : ℝ, ∀ (Y : ℂ → Angles) (Ω w d e J R : ℝ), 0 < w → d ≤ 1/4 →
      Trial P Y q g.H (fun t => r+g.V t) Ω (divisorScale τ s) M w d e →
      Tube P Y q Ω w M (divisorScale τ s) J R →
      StepData P Y q Ω w M K (divisorScale τ s) e J R ∧ Reality P Y q := by
  obtain ⟨c,pc,vert⟩ := input.signed_twist
  have ht := input.1
  have hs := input.2.1
  have pg : 0 < divisorScale τ s := by unfold divisorScale; positivity
  have pm := zero_lt_one.trans_le hm
  let γ := divisorScale τ s
  let K := max (M^4/γ) (γ/(c/M^3))
  have pk : 0 < K := (div_pos (pow_pos pm _) pg).trans_le (le_max_left _ _)
  have hi : M^4 ≤ divisorScale τ s*K := (div_le_iff₀' pg).mp (le_max_left _ _)
  have lo : divisorScale τ s/K ≤ c/M^3 :=
    (div_le_iff₀' pk).mpr ((div_le_iff₀ (by positivity : 0 < c/M^3)).mp (le_max_right _ _))
  refine ⟨K,?_⟩
  intro Y Ω w d e J R pw md x h
  obtain ⟨re,bd⟩ := x.signed g input agree pos vert pc pw md h.toGeometry
  exact ⟨⟨h.toGeometry,x.periods,pk,h.pj,h.pr,h.dq,h.tube,
    fun _ hz => (h.shear_bound hz).trans hi,lo.trans (h.mean pw ht bd),x.small⟩,re⟩

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
