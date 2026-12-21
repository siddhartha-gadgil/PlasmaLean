/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRigidArcs
public import PlasmaLean.Design.CircularAngleConstruction

/-! # Compact section and vacuum domain -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set Filter Topology Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract
open scoped RealInnerProductSpace

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}

theorem curve_compact (d : SectionWitness F R z ι) : IsCompact (range d.Z) := by
  rw [← d.per.image_Icc two_pi_pos 0]
  exact isCompact_Icc.image d.smooth.continuous

theorem in_domain (h : IrrationalTorus p R z ι) (q : Space)
    (hq : q ∈ range (torusMap R z)) : q ∈ domain :=
  h.in_domain hq

end PlasmaLean.Circular.Construction.Flow.Persist
