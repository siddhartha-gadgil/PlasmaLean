/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitNeighborhood

/-! # Magnetic collars of the two marked tori, before choosing physical size -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace
open Forms Contract Design.RationalStellarator PolynomialField Vacuum
open Fields.QSRank
open scoped Classical

namespace Resolved.Orbit
open InnerProductSpace

variable {K : Plane → Space} {R Z : ℝ → ℝ → ℝ} {U : Set Space}
  {ι : ℝ} {B : Space → Space}

theorem magnetic_collar (e : EmbeddedTorus R Z) (a : AnalyticOnNhd ℝ (Forms.torusMap R Z) univ)
    (w : Irrational ι) (f : FieldTorus B R Z ι) (u : IsOpen U)
    (m : ContDiffOn ℝ 1 B U) (s : range (Forms.torusMap R Z) ⊆ U) :
    ∃ k : Collar B, Follows k U (range (Forms.torusMap R Z)) := by
  obtain ⟨h,c,z,o⟩ := defining e a w
  let V := (U ∩ interior {x | B x ≠ 0}) ∩ near_level (Forms.torusMap R Z) h
  have j : IsOpen V := (u.inter isOpen_interior).inter isOpen_interior
  have b : V ⊆ U := fun _ t => t.1.1
  have n : ∀ x ∈ V, B x ≠ 0 := fun _ t => interior_subset t.1.2
  have i : range (Forms.torusMap R Z) ⊆ V := by
    intro x p
    exact ⟨⟨s p,mem_interior_iff_mem_nhds.mpr
      ((m.continuousOn.continuousAt (u.mem_nhds (s p))).eventually_ne
        (magnetic_nonzero e f x p))⟩,o p⟩
  obtain ⟨δ,p,r⟩ := e.periodicTorus.isCompact_range_torusMap.exists_cthickening_subset_open j i
  obtain ⟨k,h⟩ := collar_local e p c z (magnetic_normal e f c z) j (m.mono b) n r
    (fun _ x => x.2)
  exact ⟨k,h.cover,h.compact,h.inside.trans b,h.strips⟩

open Mild.Pulse.Spatial

def supportField {τ β : ℝ} (v : Device τ β) (ε : ℝ) :=
  magneticUnit ε • v.v.field v.H

theorem marked_collar {τ β ε : ℝ} {v : Device τ β} {u : InteriorSeed v.poly}
    (p : 0 < ε) (e : u.RealizedTorus (v.v.field v.H) R Z)
    (s : range (Forms.torusMap R Z) ⊆ core v.v.R v.v.z) :
    ∃ k : Collar (supportField v ε), Identifies k v ε ∧
      Follows k (core v.v.R v.v.z) (range (Forms.torusMap R Z)) := by
  have t := field_rescale (S:=R) (w:=Z) (x:=u.ι) (B:=v.v.field v.H) (L:=1) (by simpa using e.field) one_pos
    (magnetic_positive p)
  have c : ContDiffOn ℝ 1 (supportField v ε) (core v.v.R v.v.z) :=
    contDiffOn_const.smul (v.vac.contDiffOn.of_le (by norm_num))
  obtain ⟨k,r⟩ := magnetic_collar e.emb e.analytic e.irr t v.vac.isOpen c s
  exact ⟨k,fun _ _ => rfl,r⟩

theorem both_marks {τ β ε : ℝ} (v : Device τ β) (p : 0 < ε) :
    ∃ k l : Collar (supportField v ε),
      Identifies k v ε ∧ Identifies l v ε ∧
      Follows k (core v.v.R v.v.z) (range (Forms.torusMap v.pair.R v.pair.z)) ∧
      Follows l (core v.v.R v.v.z) (range (Forms.torusMap v.pair.S v.pair.w)) := by
  obtain ⟨k,i,a⟩ := marked_collar p v.pair.one v.pair.first
  obtain ⟨l,j,b⟩ := marked_collar p v.pair.two v.pair.second
  exact ⟨k,l,i,j,a,b⟩

end Resolved.Orbit

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
