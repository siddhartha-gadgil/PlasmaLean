/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallFlip
public import PlasmaLean.Design.CircularWallSides
public import PlasmaLean.Design.CircularWallSideChoice

/-! # Orienting the normal coordinates by the physical core -/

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

open PhaseData
namespace CurvedFace
variable (i : CurvedFace)

def Outward (D : Set Space) :=
  ∃ d : ℝ, 0 < d ∧ ∀ r ∈ Ioo (0:ℝ) d, ∀ q : Plane,
    i.tube (-r,q) ∈ D ∧ i.tube (r,q) ∉ closure D

theorem oriented {R z : ℝ → ℝ → ℝ} (emb : EmbeddedTorus R z)
    (ran : range i.toTestFace.map = range (torusMap R z))
    (ne : (core R z).Nonempty) (cp : IsCompact (closure (core R z))) :
    ∃ j : CurvedFace, j.toClockFace = i.toClockFace ∧ j.Outward (core R z) := by
  obtain ⟨a,pa,da⟩ := i.side_off
  obtain ⟨b,pb,db⟩ := i.flip.side_off
  let d := min a b
  have pd : 0 < d := lt_min pa pb
  have cover (x) (hx : x ∈ range (torusMap R z)) :
      i.side a ∪ i.flip.side b ∪ range (torusMap R z) ∈ 𝓝 x := by
    rw [← ran] at hx ⊢
    obtain ⟨q,rfl⟩ := hx
    apply mem_of_superset (i.tube_neighbourhood pd q)
    rintro _ ⟨⟨r,p⟩,⟨hr,_⟩,rfl⟩
    change -d < r ∧ r < d at hr
    rcases lt_trichotomy r 0 with h|h|h
    · exact Or.inl (Or.inr ⟨(-r,p),⟨⟨neg_pos.mpr h,
        (neg_lt.mp hr.1).trans_le (min_le_right _ _)⟩,trivial⟩,by rw [flip_tube,neg_neg]⟩)
    · subst r
      exact Or.inr ⟨p,by simp [tube,ray]⟩
    · exact Or.inl (Or.inl ⟨(r,p),⟨⟨h,hr.2.trans_le (min_le_left _ _)⟩,trivial⟩,rfl⟩)
  have ma (r) (hr : r ∈ Ioo (0:ℝ) d) (p) : i.tube (r,p) ∈ i.side a :=
    ⟨(r,p),⟨⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩,trivial⟩,rfl⟩
  have mb (r) (hr : r ∈ Ioo (0:ℝ) d) (p) : i.flip.tube (r,p) ∈ i.flip.side b :=
    ⟨(r,p),⟨⟨hr.1,hr.2.trans_le (min_le_right _ _)⟩,trivial⟩,rfl⟩
  change Disjoint (i.flip.side b) (range i.toTestFace.map) at db
  rw [ran] at da db
  rcases side_choice emb ne cp (i.side_path pa) (i.flip.side_path pb) da db cover with
    ⟨u,v⟩|⟨u,v⟩
  · refine ⟨i.flip,rfl,d,pd,fun r hr p => ⟨?_,disjoint_left.mp v (mb r hr p)⟩⟩
    rw [flip_tube,neg_neg]
    exact u (ma r hr p)
  · refine ⟨i,rfl,d,pd,fun r hr p => ⟨?_,disjoint_left.mp v (ma r hr p)⟩⟩
    rw [← flip_tube]
    exact u (mb r hr p)

end CurvedFace

end Persist

end PlasmaLean.Circular.Construction.Flow
