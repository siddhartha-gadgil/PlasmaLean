/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularBirthPulse

/-! # Stable magnetic axis and long guiding-centre trajectories in a common field -/

public section
namespace PlasmaLean.Circular.Construction
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter Control
open scoped Topology

/-- A harmonic vacuum field with magnetic twist and a positive-volume
open set confined for inverse-square time with a range of magnetic moments. -/
theorem birth_pulse_construction :
    ∃ (θ s A B τ : ℝ), s ∈ Ioo (-θ) θ ∧ 0 < A ∧ 0 < B ∧ θ ∈ Ioo 0 π ∧
      300*π/11 ≤ |τ| ∧ ∃ (p : Poly) (k : ℝ), (k = 0 ∨ k = 1) ∧
      ∀ y : ℝ, ∃ b : Program, quartic θ s b = y ∧
      let q := p + Control.tail k b
      IsHarmonic q ∧ Seed.Fits q ∧ VacuumField domain (target q) ∧
      Flow.PhaseData.BirthPulse q ∧ Flow.PhaseData.PhysicalPulse q ∧
      (∃ f : Flow q π, let a := 2-cos θ
        (∀ n : ℕ, ContDiffAt ℝ n f.energyAction (a,0)) ∧
        f.PeakBand a ∧ f.BounceBand a ∧ (∃ D : Flow.PhaseData f θ, ∃ h, D.Confined h)) ∧
      Nonempty (Flow q (2*π)) ∧ ∀ F : Flow q (2*π),
        F.MagneticTwist A B τ ∧
        F.RotatingSections τ ∧ F.NestedSections ∧ F.StableAxis := by
  obtain ⟨θ,s,A,B,τ,hs,hA,hB,ht,hm,p,k,hk,sel⟩ := guiding_pulse_construction
  refine ⟨θ,s,A,B,τ,hs,hA,hB,ht,hm,p,k,hk,?_⟩
  intro y
  obtain ⟨b,hy,ih,iq,hv,pulse,⟨f,cj,peak,bounce,D,h,conf⟩,existsFlow,all⟩ := sel y
  exact ⟨b,hy,ih,iq,hv,Flow.PhaseData.birth_pulse ih pulse,pulse,⟨f,cj,peak,bounce,D,h,conf⟩,existsFlow,all⟩

end PlasmaLean.Circular.Construction
