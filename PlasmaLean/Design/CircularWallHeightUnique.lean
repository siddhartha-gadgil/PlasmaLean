/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallOrientedEndpoints

/-! # Uniqueness of normal height across angular seams -/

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

namespace CurvedFace
variable (i : CurvedFace)

def UniqueBand (d : ℝ) :=
  ∀ r s : ℝ, |r| ≤ d → |s| ≤ d → ∀ q p : Plane, i.tube (r,q) = i.tube (s,p) →
    r = s ∧ i.toTestFace.map q = i.toTestFace.map p

theorem unique_band : ∃ d : ℝ, 0 < d ∧ i.UniqueBand d := by
  obtain ⟨d,pd,sep⟩ := i.separated
  have reduce (q : Plane) :
      ∃ p ∈ angularCell, i.toTestFace.map p = i.toTestFace.map q ∧
        ∀ r : ℝ, i.tube (r,p) = i.tube (r,q) := by
    obtain ⟨p,hp,e⟩ := i.tube_cell 0 q
    have eq : i.toTestFace.map p = i.toTestFace.map q := by simpa [tube,ray] using e
    obtain ⟨m,n,h⟩ := i.emb.injective p q eq
    let v : Plane := (2*π*m,2*π*n)
    have per (z) : i.toTestFace.map (z+v) = i.toTestFace.map z :=
      periodic_add_int i.emb.periodicTorus.torusMap_add_θ i.emb.periodicTorus.torusMap_add_φ z m n
    refine ⟨p,hp,eq,fun r => ?_⟩
    change q = p + v at h
    rw [h]
    simp only [tube,ray,per,i.per v per]
  refine ⟨d/2,half_pos pd,?_⟩
  intro r s hr hs q p eq
  obtain ⟨u,hu,e,f⟩ := reduce q
  obtain ⟨v,hv,g,k⟩ := reduce p
  rw [← e,← g]
  exact sep r s (hr.trans_lt (half_lt_self pd)) (hs.trans_lt (half_lt_self pd))
    u hu v hv (by rw [f,k,eq])

def Descends (v : Label) :=
  ∀ q p, i.toTestFace.map q = i.toTestFace.map p → v q = v p

theorem descends {v : Label} (px : ∀ x y, v (x+2*π,y) = v (x,y))
    (py : ∀ x y, v (x,y+2*π) = v (x,y)) : i.Descends v := by
  intro q p e
  obtain ⟨m,n,h⟩ := i.emb.injective q p e
  rw [h]
  exact (periodic_add_int (f := v) (fun ⟨x,y⟩ => by simpa using px x y)
    (fun ⟨x,y⟩ => by simpa using py x y) q m n).symm

end CurvedFace

end Persist

end PlasmaLean.Circular.Construction.Flow
