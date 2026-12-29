/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2Envelope

/-! # Recovery of all three closed-form constraints by smooth heights -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {i o : CurvedFace} {X Y U V : Map3} {A B : Plane → Plane}
    {D : Set Space} {f g : Label} {E : ℝ}

/-- Domain data needed to localize the two sides of each interface. -/
structure Collars (i o : CurvedFace) (D : Set Space) : Prop where
  disjoint : Disjoint (range i.toTestFace.map) (range o.toTestFace.map)
  inner : i.LoadStokes (core i.R i.z)
  left : i.LoadStokes (middleDomain i o)
  right : o.LoadStokes (middleDomain i o)
  outer : o.LoadStokes D
  a : range i.toTestFace.map ⊆ closure (core i.R i.z)
  b : range i.toTestFace.map ⊆ closure (middleDomain i o)
  c : range o.toTestFace.map ⊆ closure (middleDomain i o)
  d : range o.toTestFace.map ⊆ closure D

theorem recovery (geo : Collars i o D) (r : Frame i X Y) (s : Frame o U V)
    (h : Square f) (k : Square g) (load : PulledLoads i o D X Y U V f g E) :
    Half i f ∧ Half o g ∧
    ∃ E' : Finset FaceMode → ℝ, Tendsto E' atTop (𝓝 E) ∧
      ∀ S, PulledLoads i o D X Y U V (truncate i f S) (truncate o g S) (E' S) := by
  obtain ⟨p,q⟩ := regularity r s geo.disjoint h k load
  obtain ⟨_,x⟩ := tangent r.cx r.tx (fun t ht z => (r.per t ht z).1)
  obtain ⟨_,y⟩ := tangent r.cy r.ty (fun t ht z => (r.per t ht z).2)
  obtain ⟨_,u⟩ := tangent s.cx s.tx (fun t ht z => (s.per t ht z).1)
  obtain ⟨_,v⟩ := tangent s.cy s.ty (fun t ht z => (s.per t ht z).2)
  obtain ⟨a,pa,hx⟩ := residual geo.inner geo.a h p x
  obtain ⟨b,pb,hy⟩ := residual geo.left geo.b h p y
  obtain ⟨c,pc,hu⟩ := residual geo.right geo.c k q u
  obtain ⟨d,pd,hv⟩ := residual geo.outer geo.d k q v
  refine ⟨p,q,_,allowance_limit load.nonneg p q a b c d,?_⟩
  intro S
  have pi : 0 ≤ remainder i f S := tail_nonneg p S
  have po : 0 ≤ remainder o g S := tail_nonneg q S
  have en (A : Space → Space) (W : Set Space) : 0 ≤ ∫ z in W, ‖A z‖^2 :=
    integral_nonneg fun _ => sq_nonneg _
  refine ⟨allowance_nonneg,?_,?_,?_⟩
  · intro A t
    exact first_bound load.nonneg (en _ _) (mul_nonneg pa pi) (load.first _ t) (hx S A t)
  · intro A t
    exact middle_bound load.nonneg (en _ _) (mul_nonneg pb pi) (mul_nonneg pc po)
      (load.middle _ t) (hy S A t) (hu S A t)
  · intro A t
    exact last_bound load.nonneg (en _ _) (mul_nonneg pd po) (load.last _ t) (hv S A t)

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
