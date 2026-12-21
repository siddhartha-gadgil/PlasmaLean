/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularNormalForm

/-! # The rescaled image of a launch in normal form -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

/-- The linear return, its cubic angular correction and a rescaled remainder. -/
def scaledImage (A B τ : ℝ) (R : ℝ × Plane → Plane) (p : ℝ × Plane) :=
  let x := monodromy p.2
  x + p.1^2 • ((τ * energy A B p.2) • tangentMap A B x) + p.1^3 • R p

end PlasmaLean.Circular.Construction.Flow
