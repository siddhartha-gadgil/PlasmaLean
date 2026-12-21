/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRotatingSections

/-! # A stable magnetic axis and a strict mirror-action maximum in the same vacuum field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter Control
open scoped Topology

/-- All forward turns and intervening arcs are controlled for field lines
launched sufficiently near the circular axis. The programmable quartic
integral is separate from the Birkhoff coefficient of the bounce map. -/
theorem stable_axis_construction :
    ∃ θ ∈ Ioo 0 π, ∃ s ∈ Ioo (-θ) θ, ∃ A B τ : ℝ,
    0 < A ∧ 0 < B ∧ (5/2+3)*B/omega=A ∧ (3-5/2)*A/omega=B ∧
    A^2-B^2=4*(5/2)/omega ∧ 300*π/11 ≤ |τ| ∧
    ∃ (p : Poly) (k : ℝ), (k = 0 ∨ k = 1) ∧ ∀ y : ℝ, ∃ b : Program,
      quartic θ s b = y ∧
      let q := p + Control.tail k b
      IsHarmonic q ∧ Seed.Fits q ∧ VacuumField domain (target q) ∧
      (∃ f : Flow q π, (∀ᶠ z in 𝓝[≠] (0:Plane), f.labelAction θ z < f.labelAction θ 0) ∧
        ∀ᶠ z in 𝓝 (0:Plane), ∃ l r, f.Mirrors θ z.1 z.2 1 l r) ∧
      Nonempty (Flow q (2*π)) ∧ ∀ F : Flow q (2*π),
        F.MagneticTwist A B τ ∧ F.RotatingSections τ ∧ F.NestedSections ∧ F.StableAxis := by
  obtain ⟨θ,ht,s,hs,A,B,τ,hA,hB,ha,hb,hd,hm,p,k,hk,sel⟩ := magnetic_twist_construction
  have nonzero : τ ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hm)
  refine ⟨θ,ht,s,hs,A,B,τ,hA,hB,ha,hb,hd,hm,p,k,hk,?_⟩
  intro y
  obtain ⟨b,hy,ih,iq,hv,peak,F,all⟩ := sel y
  refine ⟨b,hy,ih,iq,hv,peak,F,?_⟩
  intro g
  have rot := (all g).rotating_sections ih iq hA hB ha hb hd nonzero
  exact ⟨all g,rot,g.nested_of_boundaries rot.invariant,g.stable_of_boundaries ih iq rot.invariant⟩

end PlasmaLean.Circular.Construction
