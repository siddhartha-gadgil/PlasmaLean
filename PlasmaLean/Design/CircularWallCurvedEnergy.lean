/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallCurved

/-! # Energy with the signed second fundamental forms of both faces -/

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

theorem curved_energy (i : CurvedFace) {C : ℝ} (pc : 0 < C) :
    ∃ d : ℝ, 0 < d ∧
    ∀ (o : CurvedFace) (L h : ℝ), 0 < L → 0 < h → h < d →
    ∃ e K : ℝ, 0 < e ∧ 0 < K ∧
    ∀ (f g : Plane → ℂ) (r E P : ℝ), 0 < r → r < e → 0 ≤ E → 0 ≤ P →
    o.Pairings (o.density g) L E 0 r →
    i.Pairings (i.density f) C E (o.mass (o.density g)) h →
    let W := E + P + i.term f + o.term g
    E/2 + P ≤ W ∧
      halfCost (i.coefficients (i.density f)) + halfCost (o.coefficients (o.density g)) ≤ K*W := by
  obtain ⟨J,pj,b⟩ := i.allowance
  obtain ⟨d,pd,get⟩ := separate_costs i.toClockFace pc pj
  refine ⟨d,pd,?_⟩
  intro o L h pl ph hd
  obtain ⟨A,pa,a⟩ := o.allowance
  obtain ⟨e,K,pe,pk,go⟩ := get o.toClockFace L h A pl ph hd pa
  refine ⟨e,K,pe,pk,?_⟩
  intro f g r E P pr re he hp out inside W
  apply go _ _ r E W P pr re he hp out inside
  unfold W
  linarith [b f inside.1,a g out.1]

end Persist

end PlasmaLean.Circular.Construction.Flow
