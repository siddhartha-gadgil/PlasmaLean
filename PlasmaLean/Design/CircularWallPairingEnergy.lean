/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallTransfer

/-! # Energy control from the pulled-back flux identities and component costs -/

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

theorem pairing_energy (i : ClockFace) {C J : ℝ} (pc : 0 < C) (pj : 0 < J) :
    ∃ d : ℝ, 0 < d ∧
    ∀ (o : ClockFace) (L h : ℝ), 0 < L → 0 < h → h < d →
    ∃ e K : ℝ, 0 < e ∧ 0 < K ∧
    ∀ (ρ σ : Plane → ℂ) (r E W P : ℝ), 0 < r → r < e → 0 ≤ E → 0 ≤ P →
    o.Pairings σ L E 0 r → i.Pairings ρ C E (o.mass σ) h →
    E + P - J*(i.mass ρ + o.mass σ) ≤ W →
    E/2 + P ≤ W ∧
      halfCost (i.coefficients ρ) + halfCost (o.coefficients σ) ≤ K*W := by
  obtain ⟨d,pd,get⟩ := density_energy i (show 0 < 32*C by positivity) pj
  refine ⟨d,pd,?_⟩
  intro o L h pl ph hd
  obtain ⟨e,K,pe,pk,go⟩ := get o (32*L) h (by positivity) ph hd
  refine ⟨e,K,pe,pk,?_⟩
  intro ρ σ r E W P pr re hE hP out inside lower
  have og := ClockFace.pairings out pl hE le_rfl pr
  have pf := (ClockFace.density og).1
  exact go ρ σ r E W P pr re hE hP og (ClockFace.pairings inside pc hE pf ph) lower

end Persist

end PlasmaLean.Circular.Construction.Flow
