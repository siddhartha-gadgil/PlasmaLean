/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularThermalPair

/-! # A stable magnetic axis and two thermal bands in one vacuum field -/

public section
namespace PlasmaLean.Circular.Construction
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter Control
open scoped Topology

/-- Two fixed charges and temperatures, a common energy and pitch
window and any prescribed finite number of reference periods. The field
amplitude can depend on the requested duration. -/
theorem thermal_band_construction :
    ∃ (θ s A B τ : ℝ), s ∈ Ioo (-θ) θ ∧ 0 < A ∧ 0 < B ∧ θ ∈ Ioo 0 π ∧
      300*π/11 ≤ |τ| ∧ ∃ (p : Poly) (k : ℝ), (k = 0 ∨ k = 1) ∧
      ∀ y : ℝ, ∃ b : Program, quartic θ s b = y ∧
      let q := p + Control.tail k b
      IsHarmonic q ∧ Seed.Fits q ∧ VacuumField domain (target q) ∧
      Flow.PhaseData.ThermalPair q θ ∧
      (∃ f : Flow q π, let a := 2-cos θ
        (∀ n : ℕ, ContDiffAt ℝ n f.energyAction (a,0)) ∧
        f.PeakBand a ∧ f.BounceBand a ∧ (∃ D : Flow.PhaseData f θ, ∃ h, D.Confined h)) ∧
      Nonempty (Flow q (2*π)) ∧ ∀ F : Flow q (2*π),
        F.MagneticTwist A B τ ∧
        F.RotatingSections τ ∧ F.NestedSections ∧ F.StableAxis := by
  obtain ⟨θ,s,A,B,τ,hs,hA,hB,ht,hm,p,k,hk,sel⟩ := guiding_pulse_construction
  refine ⟨θ,s,A,B,τ,hs,hA,hB,ht,hm,p,k,hk,?_⟩
  intro y
  obtain ⟨b,hy,ih,iq,hv,_,⟨f,cj,peak,bounce,D,h,conf⟩,existsFlow,all⟩ := sel y
  exact ⟨b,hy,ih,iq,hv,D.thermal_pair ih iq (D.time_horizon ih iq conf),⟨f,cj,peak,bounce,D,h,conf⟩,existsFlow,all⟩

end PlasmaLean.Circular.Construction
