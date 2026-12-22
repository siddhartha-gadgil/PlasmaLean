/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallTwoCuts

/-! # Two scalar flux constraints suffice for the physical vacuum pairing -/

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

theorem MovedPair.two_cuts {D : Set Space} {P : BoxPoint → Space} {Y : Space → Space} {η : ℝ}
    (pair : MovedPair D P Y η) :
  ∀ (Φ : Space ≃ₜ Space) (B : Space → Space),
    (∀ x ∈ D, ContDiffAt ℝ 1 Φ x) →
    (∀ x ∈ D, dist (Φ x) x ≤ η) →
    (∀ x ∈ D, (fderiv ℝ Φ x).det ≠ 0) →
    ContinuousOn B (Φ '' D) →
    (∀ ψ : Space → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      (∫ y in Φ '' D, fderiv ℝ ψ y (B y)) = 0) →
    let Q := Φ ∘ P
    ∃ W Z : BoxPoint → BoxPoint, BoxFlux 1 W ∧ BoxFlux 1 Z ∧
      (∀ p ∈ cutBox 1, fderiv ℝ P p (W p) = boxJac cartEquiv P p • Y (P p)) ∧
      (∀ p ∈ cutBox 1, fderiv ℝ Q p (Z p) = boxJac cartEquiv Q p • B (Q p)) ∧
      (TwoCuts 1 W Z → (∫ y in D, |(fderiv ℝ Φ y).det| * inner ℝ (B (Φ y)) (Y (Φ y))) =
        ∫ y in D, ‖Y y‖^2) := by
  intro Φ B reg near nz cb div Q
  obtain ⟨W,Z,w,z,ref,mov,go⟩ := pair Φ B reg near nz cb div
  exact ⟨W,Z,w,z,ref,mov,fun cuts => go (cuts.all w z)⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
