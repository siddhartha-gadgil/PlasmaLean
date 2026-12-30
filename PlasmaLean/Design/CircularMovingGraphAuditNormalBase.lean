/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNormalEnergy
public import PlasmaLean.Design.CircularMovingGraphStackClassical
public import PlasmaLean.Design.CircularMovingGraphShiftResponse

/-! # Reference fields and a genuine normal lift inside prescribed collars -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Metric

namespace TraceAudit

variable {i o : CurvedFace} {U V K L : Set Space} {F G H : Space → Space}
    {D : SurfacePair →ₗ[ℝ] (Space → Space)}

structure Base (i o : CurvedFace) (U V K : Set Space) (F G H : Space → Space) : Prop where
  dom : Stress.StackDomains i.R i.z o.R o.z U V K
  oi : i.Outward (core i.R i.z)
  oo : o.Outward (core o.R o.z)
  nest : closure (core i.R i.z) ⊆ core o.R o.z
  inside : closure (core o.R o.z) ⊆ interior K
  cf : Reference19 (closure (core i.R i.z)) (interior K) F
  cg : Reference19 (closure (core o.R o.z) \ core i.R i.z) (interior K) G
  ch : Reference19 (core o.R o.z)ᶜ (interior K) H
  vf : ∀ x ∈ core i.R i.z ∩ interior K, fieldCurl F x = 0 ∧ fieldDiv F x = 0
  vg : ∀ x ∈ (core o.R o.z \ core i.R i.z) ∩ interior K, fieldCurl G x = 0 ∧ fieldDiv G x = 0
  vh : ∀ x ∈ (core o.R o.z)ᶜ ∩ interior K, fieldCurl H x = 0 ∧ fieldDiv H x = 0
  fi : ∀ q, F (i.toTestFace.map q) = i.X (i.toTestFace.map q)
  gi : ∀ q, G (i.toTestFace.map q) = i.Y (i.toTestFace.map q)
  go : ∀ q, G (o.toTestFace.map q) = o.X (o.toTestFace.map q)
  ho : ∀ q, H (o.toTestFace.map q) = o.Y (o.toTestFace.map q)

structure Deformation (i o : CurvedFace) (K L : Set Space)
    (D : SurfacePair →ₗ[ℝ] (Space → Space)) : Prop where
  compact : IsCompact L
  sub : L ⊆ interior K
  reg : ContDiff ℝ 15 (fun p : SurfacePair × Space => D p.1 p.2)
  fix : ∀ x y, y ∉ L → D x y = 0
  shift : ShiftEnergy i o 19 D L
  first : ∀ x q, D x (i.toTestFace.map q) = synthesis 19 x.1 q • i.N q
  second : ∀ x q, D x (o.toTestFace.map q) = synthesis 19 x.2 q • o.N q
  profiles : Profiles i o 19 L D

theorem Base.axis (h : Base i o U V K F G H) : circle 0 ∈ core i.R i.z := by
  obtain ⟨δ,pδ,go'⟩ := h.oi
  exact mem_pathComponentIn_self
    (pathComponentIn_nonempty_iff.mp ⟨_,(go' _ ⟨half_pos pδ,half_lt_self pδ⟩ 0).1⟩)

theorem Base.separate (h : Base i o U V K F G H) :
    Disjoint (range i.toTestFace.map) (range o.toTestFace.map) := by
  apply disjoint_left.mpr
  intro p hp
  have m : p ∈ closure (core i.R i.z) := by
    rw [i.closure_core_eq h.oi]
    exact .inr hp
  exact pathComponentIn_subset (h.nest m)

theorem Base.deform (h : Base i o U V K F G H) {W : Set Space} (w : IsOpen W)
    (sk : W ⊆ interior K) (si : range i.toTestFace.map ⊆ W) (so : range o.toTestFace.map ⊆ W) :
    ∃ D L, L ⊆ W ∧ Deformation i o K L D := by
  obtain ⟨D,L,cp,off,pr,c,fix,fg,_,sm,sh⟩ :=
    i.normal_pair_square o (m := 15) (n := 18) (by decide) (by decide) w.isClosed_compl
      (disjoint_compl_left_iff_subset.mpr si) (disjoint_compl_left_iff_subset.mpr so) h.separate
  have sub := disjoint_compl_left_iff_subset.mp off
  exact ⟨D,L,sub,cp,sub.trans sk,c,fix,⟨sm,sh⟩,
    fun x q => add_left_cancel (fg x q).1,fun x q => add_left_cancel (fg x q).2,pr⟩


end TraceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
