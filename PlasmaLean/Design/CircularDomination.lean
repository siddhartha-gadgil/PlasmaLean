/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPressureLaw

/-! # Domination by a variable norm along straight segments -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly}

open Fields Forms Contract
open scoped RealInnerProductSpace

/-- An upper bound along every segment, tested against all constant majorants. -/
def Dominated (A : (ℝ × ℝ) → (ℝ × ℝ →L[ℝ] Space)) (F : ℝ × ℝ → ℝ) : Prop :=
  ∀ (x y : ℝ × ℝ) (M : ℝ), (∀ z ∈ segment ℝ x y, ‖A z (y-x)‖ ≤ M) → F y - F x ≤ M

end PlasmaLean.Circular.Construction.Flow
