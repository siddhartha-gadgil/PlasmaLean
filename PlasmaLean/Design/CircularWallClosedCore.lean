/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallGraphShellEndpoints

/-! # Closure of the core at an outward oriented face -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist






open Filter Topology


open PhaseData

theorem CurvedFace.core_off (i : CurvedFace) :
    Disjoint (core i.R i.z) (range i.toTestFace.map) :=
  Set.disjoint_left.mpr fun _ h => pathComponentIn_subset h

theorem CurvedFace.closure_core_eq (i : CurvedFace) (o : i.Outward (core i.R i.z)) :
    closure (core i.R i.z) = core i.R i.z ∪ range i.toTestFace.map := by
  apply Subset.antisymm
  · intro x hx
    by_cases h : x ∈ core i.R i.z
    · exact Or.inl h
    exact Or.inr (component_frontier i.emb.periodicTorus.isCompact_range_torusMap.isClosed
      (circle 0) ⟨hx,fun e => h (interior_subset e)⟩)
  · refine union_subset subset_closure ?_
    rintro _ ⟨q,rfl⟩
    obtain ⟨d,pd,high⟩ := i.height_positive o one_pos
    by_contra off
    have m : i.tube (0,q) ∉ closure (core i.R i.z) := by
      simpa [CurvedFace.tube,CurvedFace.ray] using off
    exact lt_irrefl (0:ℝ) (high (0,q) (by simpa using pd) m).1

end Persist

end PlasmaLean.Circular.Construction.Flow
