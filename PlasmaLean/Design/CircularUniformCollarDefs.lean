/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularUniformCauchyGraph
public import PlasmaLean.Design.CircularCollarConstruction

/-! # Uniform local vacuum extensions along a surface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Cauchy
open Fields

open Set Filter Topology Vacuum

def UniformExtends {ι : Type*} (K : Plane → Space) (X : ι → Plane → Space) (x : Plane) :=
  ∃ (Ω : Set Space) (B : ι → Space → Space) (D : ℝ), IsOpen Ω ∧ K x ∈ Ω ∧
    (∀ i, VacuumField Ω (B i)) ∧ (∀ p ∈ Ω, ∀ i, ‖B i p‖ ≤ D ∧ ‖fderiv ℝ (B i) p‖ ≤ D) ∧
    ∀ᶠ y in 𝓝 x, ∀ i, B i (K y) = X i y

end PlasmaLean.Circular.Construction.Flow.Cauchy
