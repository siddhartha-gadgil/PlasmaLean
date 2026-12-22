/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallGraphShellEndpoints

/-! # Flux pairing on the physical shell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist






open Filter Topology



def PhysicalPair (D : Set Space) (P Q : BoxPoint → Space) (Y B : Space → Space)
    (J : Space → ℝ) :=
  ∃ W Z : BoxPoint → BoxPoint, ContinuousOn W (cutBox 1) ∧ ContinuousOn Z (cutBox 1) ∧
    (∀ p ∈ cutBox 1, fderiv ℝ P p (W p) = boxJac cartEquiv P p • Y (P p)) ∧
    (∀ p ∈ cutBox 1, fderiv ℝ Q p (Z p) = boxJac cartEquiv P p • J (P p) • B (P p)) ∧
    (FluxTests 1 W → FluxTests 1 Z → SameCuts 1 W Z →
      ∀ X : Space → Space, (∀ p ∈ openCell 1, X (P p) = Y (Q p)) →
        (∫ y in D, J y * inner ℝ (B y) (X y)) = ∫ y in D, ‖Y y‖^2)

theorem PullbackPair.physical {D : Set Space} {P Q : BoxPoint → Space}
    {Y B : Space → Space} {J : Space → ℝ} (a : PullbackPair P Q Y B J)
    (e : P '' cutBox 1 = D) : PhysicalPair D P Q Y B J := by
  rw [← e]
  exact a

end Persist

end PlasmaLean.Circular.Construction.Flow
