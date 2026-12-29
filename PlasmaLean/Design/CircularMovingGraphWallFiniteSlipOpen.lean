/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEndpointTrial
public import PlasmaLean.Design.CircularMovingGraphWallCloseHeights

/-! # Retraction and magnetic tangency on the open plasma shell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallPath.Nonlinear

namespace Slip

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)


open Endpoint

/-- Passing to the interior keeps the inward displacement valid even at
a boundary component which the original cell includes. -/
theorem advance_interior {X : Space → Space} (h : Advances D X) : Advances (interior D) X := by
  intro x hx
  have sub : closure (interior D) ⊆ closure D := closure_mono interior_subset
  filter_upwards [h x (sub hx)] with p hp hy ht
  rw [interior_interior]
  exact hp (sub hy) ht

/-- Each boundary component has its own inward direction. Choosing both
fields before multiplying by time gives one retreat for the open shell. -/
theorem open_retreat (i o : CurvedFace) (oi : i.Outward (core i.R i.z))
    (oo : o.Outward (core o.R o.z)) (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (cp : IsCompact (closure (core o.R o.z))) :
    Retreat (interior (core o.R o.z \ core i.R i.z)) := by
  have dis : Disjoint (range i.toTestFace.map) (range o.toTestFace.map) := by
    have k : range i.toTestFace.map ⊆ closure (core i.R i.z) := by
      rw [i.closure_core_eq oi]
      exact subset_union_right
    exact disjoint_left.mpr fun _ hx => pathComponentIn_subset (nest (k hx))
  obtain ⟨X,cx,xi,xo⟩ := carrier i 1 o.emb.periodicTorus.isCompact_range_torusMap.isClosed
    dis.symm
  obtain ⟨Y,cy,yo,yi⟩ := carrier o (-1) i.emb.periodicTorus.isCompact_range_torusMap.isClosed
    dis
  have hi : Carries i (X+Y) 1 := by simpa using xi.add (zero_carrier yi)
  have ho : Carries o (X+Y) (-1) := by simpa using (zero_carrier xo).add yo
  have c := cx.add cy
  exact (advance_interior ((ho.inside c.continuous oo).inter
    (hi.outside c.continuous oi))).retreat c
    (cp.of_isClosed_subset isClosed_closure (closure_mono (interior_subset.trans inter_subset_left)))


include u in
theorem retreat : Retreat (core v.S v.w \ closure (core v.R v.z)) := by
  have h := (open_retreat i o u.ref.oi u.ref.oo u.ref.nest u.ref.dom.co).move u.reg
  rwa [Ψ.image_interior,image_sdiff Ψ.injective,u.outer,u.inner,Set.sdiff_eq,
    interior_inter,v.dom.oo.interior_eq,interior_compl,← Set.sdiff_eq] at h

include u in
theorem measure :
    volume.restrict (core v.S v.w \ closure (core v.R v.z)) =
    volume.restrict (core v.S v.w \ core v.R v.z) := by
  have h := WallClose.middle_ae i u.ref.oi u.reg u.inner v.dom.oi v.dom.oo
  have eq := Measure.restrict_eq_self_of_ae_mem h
  rwa [Measure.restrict_restrict isOpen_interior.measurableSet,
    inter_eq_self_of_subset_left interior_subset,Set.sdiff_eq,interior_inter,
    v.dom.oo.interior_eq,interior_compl,← Set.sdiff_eq] at eq

include u in
theorem side : Side (core v.S v.w \ closure (core v.R v.z)) v.G := by
  have sub : core v.S v.w \ closure (core v.R v.z) ⊆ core v.S v.w \ core v.R v.z :=
    fun _ h => ⟨h.1,fun m => h.2 (subset_closure m)⟩
  have s := middle_side u
  obtain ⟨Ω,op,r,c⟩ := s.ext
  exact ⟨s.cp.of_isClosed_subset isClosed_closure (closure_mono sub),
    v.dom.oo.measurableSet.diff isClosed_closure.measurableSet,
    ⟨Ω,op,(closure_mono sub).trans r,c⟩,
    fun x hx => s.curl x (sub hx),fun x hx => s.div x (sub hx)⟩

include u in
theorem tangent : NoThrough (core v.S v.w \ closure (core v.R v.z))
    (closure (core v.S v.w \ core v.R v.z)) v.G := by
  intro ψ c
  rw [measure u]
  exact MaterialPath.middle_noThrough u ψ c

end Slip
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
