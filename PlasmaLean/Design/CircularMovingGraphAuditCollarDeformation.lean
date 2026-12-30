/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditCollarOrder
public import PlasmaLean.Design.CircularMovingGraphAuditNormalBase

/-! # The trace and coil chart has a bounded half-order lift -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real Metric
namespace TraceAudit

open Frequency CurvedFace LiftAudit LiftAudit.Collar

/-- In the very chart used for the trace and shape equations, the
outward displacement is the sum of two bounded linear extensions of
Sobolev order 19+1/2 in product coordinates. Each preserves its own
prescribed open collar. -/
theorem Deformation.psi {i o : CurvedFace} {D : SurfacePair →ₗ[ℝ] (Space → Space)}
    {K L V W : Set Space} (lift : Deformation i o K L D)
    (a : IsOpen V) (b : IsOpen W) (dis : Disjoint V W)
    (u : range i.toTestFace.map ⊆ V) (v : range o.toTestFace.map ⊆ W)
    (sub : L ⊆ V ∪ W) :
    ∃ (E : Extension i V) (F : Extension o W), HalfOrder i 19 E.E ∧
      HalfOrder o 19 F.E ∧ (∀ x, LiftAudit.displacement E F x = D (-x)) ∧
      ∃ C > (0:ℝ), ∃ δ > (0:ℝ), ∀ x : SurfacePair, ‖x‖ < δ → Controlled E F C x := by
  obtain ⟨A,B,d,e,first,other,left,right,_,eq⟩ := lift.profiles
  have va := localize first.1 a b dis u (left.trans sub)
  have wb := localize other.1 b a dis.symm v
    (right.trans (sub.trans (subset_of_eq (union_comm V W))))
  have ca : ContDiff ℝ 15 (fun p : ScalarModes × Space => A p.1 p.2) := by
    have z : ContDiff ℝ 15 (fun p : ScalarModes × Space => D (p.1,0) p.2) :=
      lift.reg.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)
    simpa only [eq,map_zero,add_zero] using z
  have cb : ContDiff ℝ 15 (fun p : ScalarModes × Space => B p.1 p.2) := by
    have z : ContDiff ℝ 15 (fun p : ScalarModes × Space => D (0,p.1) p.2) :=
      lift.reg.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
    simpa only [eq,map_zero,zero_add] using z
  obtain ⟨E,eE,be⟩ := outward first va ca
  obtain ⟨F,eF,bf⟩ := outward other wb cb
  obtain ⟨C,p,h⟩ := controlled E F u v dis
  obtain ⟨δ,r,t⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨E,F,be,bf,?_,C,p,δ,r,fun x hx => t (by simpa [Metric.mem_ball] using hx)⟩
  intro x
  change E.E x.1 + F.E x.2 = _
  rw [eE,eF,eq]
  simp

end TraceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
