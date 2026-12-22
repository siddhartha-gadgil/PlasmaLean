/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallClosedCore
public import PlasmaLean.Design.CircularWallCompactBand
public import PlasmaLean.Design.CircularStackContinuation

/-! # Connectivity of the open plasma annulus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.CurvedFace

open PhaseData

def annulus (j i : CurvedFace) : Set Space := core i.R i.z \ closure (core j.R j.z)

variable (j i : CurvedFace)

theorem annulus_open : IsOpen (j.annulus i) :=
  (i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn
    (circle 0)).sdiff isClosed_closure

theorem punctured_connected {D : Set Space} (io : IsOpen D) (outer : IsPreconnected D) (oj : j.Outward (core j.R j.z))
    (nest : closure (core j.R j.z) ⊆ D) : IsPreconnected (D \ closure (core j.R j.z)) := by
  have cl := j.closure_core_eq oj
  have jo := j.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn
    (circle 0)
  have cover : range j.toTestFace.map ⊆ closure (core j.R j.z) := by rw [cl]; exact subset_union_right
  have inc := cover.trans nest
  obtain ⟨a,pa,ray⟩ := oj
  obtain ⟨b,pb,sub⟩ := j.small_strip io inc
  let d := min a b
  have pd : 0 < d := lt_min pa pb
  have side : j.side d ⊆ (D \ closure (core j.R j.z)) := by
    rintro _ ⟨⟨r,q⟩,⟨hr,_⟩,rfl⟩
    exact ⟨sub r (by rw [abs_of_pos hr.1]; exact hr.2.le.trans (min_le_right _ _)) q,
      (ray r ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩ q).2⟩
  have fill {U : Set Space} (hu : IsOpen U) (incl : j.side d ⊆ U) :
      IsOpen (closure (core j.R j.z) ∪ U) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x (hx|hx)
    · rw [cl] at hx
      rcases hx with inner|⟨q,rfl⟩
      · exact mem_of_superset (jo.mem_nhds inner) (subset_closure.trans subset_union_left)
      apply mem_of_superset (j.tube_neighbourhood pd q)
      rintro _ ⟨⟨r,p⟩,⟨hr,_⟩,rfl⟩
      change -d < r ∧ r < d at hr
      rcases lt_trichotomy r 0 with h|h|h
      · left
        have m := (ray (-r) ⟨neg_pos.mpr h,(neg_lt.mp hr.1).trans_le (min_le_left _ _)⟩ p).1
        rw [neg_neg] at m
        exact subset_closure m
      · subst r
        exact Or.inl (cover ⟨p,by simp [tube,CurvedFace.ray]⟩)
      · exact Or.inr (incl ⟨(r,p),⟨⟨h,hr.2⟩,trivial⟩,rfl⟩)
    · exact mem_of_superset (hu.mem_nhds hx) subset_union_right
  have extend {U V : Set Space} (hu : IsOpen U) (hv : IsOpen V)
      (cov : (D \ closure (core j.R j.z)) ⊆ U ∪ V) (off : (D \ closure (core j.R j.z)) ∩ (U ∩ V) = ∅)
      (small : j.side d ⊆ U) : (D \ closure (core j.R j.z)) ⊆ U := by
    have dis : Disjoint (closure (core j.R j.z) ∪ U) ((D \ closure (core j.R j.z)) ∩ V) := by
      apply disjoint_left.mpr
      rintro x (hx|hx) ⟨hy,hv'⟩
      · exact hy.2 hx
      · exact Set.eq_empty_iff_forall_notMem.mp off x ⟨hy,hx,hv'⟩
    have big : D ⊆ (closure (core j.R j.z) ∪ U) ∪ ((D \ closure (core j.R j.z)) ∩ V) := by
      intro x hx
      by_cases h : x ∈ closure (core j.R j.z)
      · exact Or.inl (Or.inl h)
      exact (cov ⟨hx,h⟩).elim (fun m => Or.inl (Or.inr m)) (fun m => Or.inr ⟨⟨hx,h⟩,m⟩)
    have all := outer.subset_left_of_subset_union (fill hu small) ((io.sdiff isClosed_closure).inter hv)
      dis big ⟨_,inc (mem_range_self 0),Or.inl (cover (mem_range_self 0))⟩
    exact fun _ h => (all h.1).resolve_left h.2
  apply isPreconnected_iff_subset_of_disjoint.mpr
  intro U V hu hv cov off
  have empty : j.side d ∩ (U ∩ V) = ∅ :=
    eq_empty_of_subset_empty (by rw [← off]; exact inter_subset_inter side Subset.rfl)
  rcases isPreconnected_iff_subset_of_disjoint.mp (j.side_path pd).isConnected.isPreconnected U V hu hv
      (side.trans cov) empty with e|e
  · exact Or.inl (extend hu hv cov off e)
  · exact Or.inr (extend hv hu (union_comm U V ▸ cov) (by rw [inter_comm V U]; exact off) e)

theorem annulus_connected (oj : j.Outward (core j.R j.z))
    (nest : closure (core j.R j.z) ⊆ core i.R i.z) : IsPreconnected (j.annulus i) := by
  have io := i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn
    (circle 0)
  have inc : range j.toTestFace.map ⊆ core i.R i.z := by
    apply Subset.trans _ nest
    rw [j.closure_core_eq oj]
    exact subset_union_right
  exact j.punctured_connected io (isPathConnected_pathComponentIn (pathComponentIn_nonempty_iff.mp
    ((range_nonempty _).mono inc))).isConnected.isPreconnected oj nest

theorem exterior_connected (oj : j.Outward (core j.R j.z)) :
    IsPreconnected (closure (core j.R j.z))ᶜ := by
  simpa only [Set.sdiff_eq,univ_inter] using j.punctured_connected isOpen_univ isPreconnected_univ oj (subset_univ _)

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
