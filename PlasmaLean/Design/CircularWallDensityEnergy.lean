/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallDensityFlux

/-! # A two-interface energy bound for continuous surface densities -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

theorem density_energy (i : ClockFace) {C J : ℝ} (pc : 0 < C) (pj : 0 < J) :
    ∃ d : ℝ, 0 < d ∧
    ∀ (o : ClockFace) (L h : ℝ), 0 < L → 0 < h → h < d →
    ∃ e K : ℝ, 0 < e ∧ 0 < K ∧
    ∀ (ρ σ : Plane → ℂ) (r E W P : ℝ), 0 < r → r < e → 0 ≤ E → 0 ≤ P →
    o.Density σ L E 0 r → i.Density ρ C E (o.mass σ) h →
    E + P - J*(i.mass ρ + o.mass σ) ≤ W →
    E/2 + P ≤ W ∧
      halfCost (i.coefficients ρ) + halfCost (o.coefficients σ) ≤ K*W := by
  obtain ⟨d,pd,get⟩ := thin_energy i pc pj
  refine ⟨d,pd,?_⟩
  intro o L h pl ph hd
  obtain ⟨e,K,pe,pk,go⟩ := get o L h pl ph hd
  refine ⟨e,K,pe,pk,?_⟩
  intro ρ σ r E W P pr re hE hP out inside lower
  obtain ⟨pF,g,hg,eg⟩ := ClockFace.density out
  obtain ⟨pD,f,hf,ef⟩ := ClockFace.density inside
  rw [← ef,← eg]
  exact go f g r E _ _ W P pr re hE pD pF hP hg hf lower

end Persist

end PlasmaLean.Circular.Construction.Flow
