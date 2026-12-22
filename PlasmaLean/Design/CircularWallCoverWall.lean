/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallRadialWall
public import PlasmaLean.Design.CircularWallClosedCore
public import PlasmaLean.Design.CircularWallStretchImage

/-! # The stretched vacuum chart covers exactly the closed physical shell -/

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

theorem cover_wall (i : CurvedFace) (o : i.Outward (core i.R i.z)) :
    ∃ d : ℝ, 0 < d ∧ ∀ {V : Set Space}, V ⊆ i.strip d →
    ∀ {R z : ℝ → ℝ → ℝ}, WallShell i.toClockFace V R z →
    ∀ {b : Label}, Height b d →
    range (torusMap R z) = range (fun q => i.tube (b q,q)) →
    (i.tube ∘ stretch b) '' cutBox 1 = closure (core R z) \ core i.R i.z := by
  obtain ⟨a,pa,sep⟩ := i.unique_band
  have closed := i.closure_core_eq o
  obtain ⟨h,ph,side⟩ := o
  let d := min a (h/2)
  have pd : 0 < d := lt_min pa (half_pos ph)
  have dh : d < h := (min_le_right _ _).trans_lt (half_lt_self ph)
  have uniq : i.UniqueBand d := fun r s hr hs =>
    sep r s (hr.trans (min_le_left _ _)) (hs.trans (min_le_left _ _))
  refine ⟨d,pd,?_⟩
  intro V inc R z wall b hb graph
  have rad := i.radial_wall pd uniq (side d ⟨pd,dh⟩) inc wall hb graph
  obtain ⟨Φ,_,eq,im,_⟩ := wall.ambient
  have cl : closure (core R z) = core R z ∪ range (fun q => i.tube (b q,q)) := by
    rw [← im,← Φ.image_closure,closed,image_union,eq,graph]
  rw [i.stretch_image hb]
  apply Subset.antisymm
  · rintro _ ⟨q,r,⟨pr,le⟩,rfl⟩
    have rd := le.trans_lt (hb.small q).2
    refine ⟨?_,?_⟩
    · rw [cl]
      rcases le.eq_or_lt with e|lt
      · exact Or.inr ⟨q,by rw [e]⟩
      · exact Or.inl ((rad q (by rwa [abs_of_nonneg pr]) lt.ne).mpr lt)
    · rcases pr.eq_or_lt with e|lt
      · subst r
        exact fun hx => Set.disjoint_left.mp i.core_off hx ⟨q,by simp [tube,ray]⟩
      · exact fun hx => (side r ⟨lt,rd.trans dh⟩ q).2 (subset_closure hx)
  · intro x hx
    have hx' := inc (wall.shell hx)
    rw [cl] at hx
    rcases hx with ⟨hin|⟨q,rfl⟩,off⟩
    · obtain ⟨⟨r,q⟩,⟨hr,_⟩,rfl⟩ := hx'
      have rd : |r| < d := abs_lt.mpr hr
      refine ⟨q,r,⟨?_,?_⟩,rfl⟩
      · by_contra! lt
        have inside := (side (-r) ⟨neg_pos.mpr lt,by linarith [(abs_lt.mp rd).1]⟩ q).1
        rw [neg_neg] at inside
        exact off inside
      · by_cases e : r = b q
        · exact e.le
        exact ((rad q rd e).mp hin).le
    · exact ⟨q,b q,⟨(hb.small q).1.le,le_rfl⟩,rfl⟩

end CurvedFace

end Persist

end PlasmaLean.Circular.Construction.Flow
