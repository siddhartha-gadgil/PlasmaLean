/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallMatchedSeams

/-! # Matching the seams of a variable-height chart -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist






open Filter Topology


theorem CurvedFace.stretch_seams (i : CurvedFace) {b : Label} {d : ℝ}
    (sep : i.UniqueBand d) (hb : Height b d) : MatchedSeams (i.tube ∘ stretch b) := by
  have bound (p : BoxPoint) (hp : p ∈ cutBox 1) : |p.1*b p.2| ≤ d := by
    obtain ⟨bp,bd⟩ := hb.small p.2
    rw [abs_of_nonneg (mul_nonneg hp.1.1 bp.le)]
    exact (mul_le_of_le_one_left bp.le hp.1.2).trans bd.le
  intro u hu p hp q hq e
  obtain ⟨eq,same⟩ := sep _ _ (bound p hp) (bound q hq) p.2 q.2 e
  have des := i.descends hb.px hb.py
  rw [← des _ _ same] at eq
  have first := mul_right_cancel₀ (hb.small p.2).1.ne' eq
  obtain ⟨m,n,deck⟩ := i.emb.injective _ _ same
  let v : Plane := (2*π*m,2*π*n)
  have per (z) : i.toTestFace.map (z+v) = i.toTestFace.map z :=
    periodic_add_int i.emb.periodicTorus.torusMap_add_θ i.emb.periodicTorus.torusMap_add_φ z m n
  refine ⟨(0,v),Prod.ext (by simpa using first.symm) deck,?_,?_⟩
  · rintro ⟨s,z⟩
    simp [stretch,CurvedFace.tube,CurvedFace.ray,per,des _ _ (per z),i.per v per]
  · rintro ⟨s,z⟩
    have a := i.descends (v := fun y => u (s,y)) (hu.1 s) (hu.2 s)
    simpa [Prod.mk_add_mk] using a _ _ (per z)

end Persist

end PlasmaLean.Circular.Construction.Flow
