/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallGraphShellEndpoints

/-! # Image of a stretched normal chart -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


theorem CurvedFace.stretch_image (i : CurvedFace) {b : Label} {d : ℝ} (hb : Height b d) :
    (i.tube ∘ stretch b) '' cutBox 1 =
      {x | ∃ q : Plane, ∃ r ∈ Icc 0 (b q), i.tube (r,q) = x} := by
  apply Subset.antisymm
  · rintro _ ⟨p,hp,rfl⟩
    have bp := (hb.small p.2).1.le
    exact ⟨p.2,p.1*b p.2,⟨mul_nonneg hp.1.1 bp,mul_le_of_le_one_left bp hp.1.2⟩,rfl⟩
  · rintro _ ⟨q,r,hr,rfl⟩
    obtain ⟨p,hp,e⟩ := i.tube_cell 0 q
    have eq : i.toTestFace.map p = i.toTestFace.map q := by simpa [tube,ray] using e
    have bp := (hb.small p).1
    have le := hr.2.trans_eq (i.descends hb.px hb.py p q eq).symm
    refine ⟨(r/b p,p),⟨⟨div_nonneg hr.1 bp.le,(div_le_one bp).mpr le⟩,hp⟩,?_⟩
    change i.tube (r/b p*b p,p) = i.tube (r,q)
    rw [div_mul_cancel₀ _ bp.ne']
    obtain ⟨m,n,h⟩ := i.emb.injective p q eq
    let v : Plane := (2*π*m,2*π*n)
    have per (z) : i.toTestFace.map (z+v) = i.toTestFace.map z :=
      periodic_add_int i.emb.periodicTorus.torusMap_add_θ i.emb.periodicTorus.torusMap_add_φ z m n
    change q = p + v at h
    rw [h]
    simp only [tube,ray,per,i.per v per]

end PlasmaLean.Circular.Construction.Flow.Persist
