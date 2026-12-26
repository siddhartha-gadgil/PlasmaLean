/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphLocalGraphs
public import PlasmaLean.Design.CircularMovingGraphExteriorRealization
public import PlasmaLean.Design.CircularMovingGraphContinued

/-! # Global exterior realization on prescribed small graphs -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Metric

theorem collar_graphs (i o : CurvedFace) {s : ℕ} (hs : 19 ≤ s) (pi : ∀ a b, 0 < i.R a b)
    (po : ∀ a b, 0 < o.R a b) {K U V : Set Space}
    (dom : Stress.StackDomains i.R i.z o.R o.z U V K)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (inside : closure (core o.R o.z) ⊆ interior K)
    {F G H : Space → Space}
    (cf : RegularOnSupport (closure (core i.R i.z)) (interior K) F)
    (cg : RegularOnSupport (closure (core o.R o.z) \ core i.R i.z) (interior K) G)
    (ch : ContDiffOn ℝ 14 H (interior K))
    (vf : ∀ x ∈ core i.R i.z ∩ interior K, fieldCurl F x = 0 ∧ fieldDiv F x = 0)
    (vg : ∀ x ∈ (core o.R o.z \ core i.R i.z) ∩ interior K, fieldCurl G x = 0 ∧ fieldDiv G x = 0)
    {Ω : Set Space} (op : IsOpen Ω) (ext : (core o.R o.z)ᶜ ⊆ Ω)
    (vh : ∀ x ∈ Ω ∩ interior K, fieldCurl H x = 0 ∧ fieldDiv H x = 0)
    (fi : ∀ q, F (i.toTestFace.map q) = i.X (i.toTestFace.map q))
    (gi : ∀ q, G (i.toTestFace.map q) = i.Y (i.toTestFace.map q))
    (go : ∀ q, G (o.toTestFace.map q) = o.X (o.toTestFace.map q))
    (ho : ∀ q, H (o.toTestFace.map q) = o.Y (o.toTestFace.map q)) :
    ∀ᶠ x : SurfacePair in 𝓝 0,
      ∃ (S : Set Space) (P Q H' : Space → Space),
        IsCompact S ∧ S ⊆ interior K ∧
        closure (core (i.movedR s x.1) (i.movedZ s x.1)) ⊆ core (o.movedR s x.2) (o.movedZ s x.2) ∧
        LocalVacuum (i.movedR s x.1) (i.movedZ s x.1) (o.movedR s x.2) (o.movedZ s x.2)
          S P Q H' ∧
        (core (o.movedR s x.2) (o.movedZ s x.2))ᶜ ⊆ Ω ∧
        ∃ g : HarmonicSide (core (o.movedR s x.2) (o.movedZ s x.2))ᶜ,
          MemLp g.Y 2 (volume.restrict (core (o.movedR s x.2) (o.movedZ s x.2))ᶜ) ∧
          ∀ y ∈ interior S, H y + g.Y y = H' y := by
  obtain ⟨D,L,cp,sub,_,c,fix,_,_,_,_,_,_,_,_,_,_,_,_,ev⟩ :=
    graph_stack_classical i o hs pi po dom oi oo nest inside cf cg
      ⟨_,isOpen_interior,inter_subset_right,ch⟩ vf vg (fun x m => vh x ⟨ext m.1,m.2⟩) fi gi go ho
  have prim := eventual_transport_primitive D cp c.continuous fix dom.oo.isClosed_compl
    (H := H) ⟨Ω ∩ interior K,op.inter isOpen_interior,fun _ m => ⟨ext m.1,sub m.2⟩,
      (ch.mono inter_subset_right).of_le (by norm_num),fun y m => (vh y m).1⟩
  filter_upwards [ev,prim,move_subset D op ext dom.oo.isClosed_compl cp c.continuous fix]
    with x ex pr rem
  obtain ⟨Ψ,mov,h,⟨u,v,w,_,_,sol,_,S,P,Q,H',cs,win,inc,sk,p,q,r,ti,tj,tk,tl⟩,
    ci,co,ei,eo,dm,nested,_⟩ := ex
  have mi : movedPoint Ψ i = Forms.torusMap (i.movedR s x.1) (i.movedZ s x.1) := by
    exact (show movedPoint Ψ i = _ from funext ci).trans (i.chart_eq pi _)
  have mo : movedPoint Ψ o = Forms.torusMap (o.movedR s x.2) (o.movedZ s x.2) := by
    exact (show movedPoint Ψ o = _ from funext co).trans (o.chart_eq po _)
  rw [ei,eo] at nested
  have img := rem Ψ mov
  have img' := img
  rw [image_compl_eq Ψ.bijective,eo] at img'
  refine ⟨S,P,Q,H',cs,sk,nested,h.local_vacuum i o dm oo mi mo ei eo inc p q r ti tj tk tl,img',?_⟩
  obtain ⟨ζ,cz,kz,dz⟩ := pr Ψ mov h
  have sk' : interior S ⊆ interior K := interior_subset.trans sk
  have result := exterior_realization D o oo dom.co dom.oo h cp fix mov sol win inc r
    ((ch.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 14)).mono sk')
    (fun y m => (vh y ⟨img (interior_subset m.1),sk' m.2⟩).2) cz kz dz
  rw [image_compl_eq Ψ.bijective,eo] at result
  exact result

theorem realized_graphs (i o : CurvedFace) {s : ℕ} (hs : 19 ≤ s) (pi : ∀ a b, 0 < i.R a b)
    (po : ∀ a b, 0 < o.R a b) {K U V : Set Space}
    (dom : Stress.StackDomains i.R i.z o.R o.z U V K)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (inside : closure (core o.R o.z) ⊆ interior K)
    {F G H : Space → Space}
    (cf : RegularOnSupport (closure (core i.R i.z)) (interior K) F)
    (cg : RegularOnSupport (closure (core o.R o.z) \ core i.R i.z) (interior K) G)
    (ch : ContDiffOn ℝ 14 H (interior K))
    (vf : ∀ x ∈ core i.R i.z ∩ interior K, fieldCurl F x = 0 ∧ fieldDiv F x = 0)
    (vg : ∀ x ∈ (core o.R o.z \ core i.R i.z) ∩ interior K, fieldCurl G x = 0 ∧ fieldDiv G x = 0)
    (vh : ∀ x ∈ interior K, fieldCurl H x = 0 ∧ fieldDiv H x = 0)
    (fi : ∀ q, F (i.toTestFace.map q) = i.X (i.toTestFace.map q))
    (gi : ∀ q, G (i.toTestFace.map q) = i.Y (i.toTestFace.map q))
    (go : ∀ q, G (o.toTestFace.map q) = o.X (o.toTestFace.map q))
    (ho : ∀ q, H (o.toTestFace.map q) = o.Y (o.toTestFace.map q)) :
    ∀ᶠ x : SurfacePair in 𝓝 0,
      ∃ (S : Set Space) (P Q H' : Space → Space),
        IsCompact S ∧ S ⊆ interior K ∧
        closure (core (i.movedR s x.1) (i.movedZ s x.1)) ⊆ core (o.movedR s x.2) (o.movedZ s x.2) ∧
        LocalVacuum (i.movedR s x.1) (i.movedZ s x.1) (o.movedR s x.2) (o.movedZ s x.2)
          S P Q H' ∧
        ∃ g : HarmonicSide (core (o.movedR s x.2) (o.movedZ s x.2))ᶜ,
          MemLp g.Y 2 (volume.restrict (core (o.movedR s x.2) (o.movedZ s x.2))ᶜ) ∧
          ∀ y ∈ interior S, H y + g.Y y = H' y := by
  filter_upwards [collar_graphs i o hs pi po dom oi oo nest inside cf cg ch vf vg
    isOpen_univ (subset_univ _) (fun x m => vh x m.2) fi gi go ho] with x hx
  obtain ⟨S,P,Q,R,cs,sk,nested,a,_,g⟩ := hx
  exact ⟨S,P,Q,R,cs,sk,nested,a,g⟩

theorem fixed_incident_graphs (i o : CurvedFace) {s : ℕ} (hs : 19 ≤ s) (pi : ∀ a b, 0 < i.R a b)
    (po : ∀ a b, 0 < o.R a b) {K U V : Set Space}
    (dom : Stress.StackDomains i.R i.z o.R o.z U V K)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (inside : closure (core o.R o.z) ⊆ interior K)
    {F G H : Space → Space}
    (cf : RegularOnSupport (closure (core i.R i.z)) (interior K) F)
    (cg : RegularOnSupport (closure (core o.R o.z) \ core i.R i.z) (interior K) G)
    (ch : ContDiffOn ℝ 14 H (interior K))
    (vf : ∀ x ∈ core i.R i.z ∩ interior K, fieldCurl F x = 0 ∧ fieldDiv F x = 0)
    (vg : ∀ x ∈ (core o.R o.z \ core i.R i.z) ∩ interior K, fieldCurl G x = 0 ∧ fieldDiv G x = 0)
    (vh : ∀ x ∈ interior K, fieldCurl H x = 0 ∧ fieldDiv H x = 0)
    (fi : ∀ q, F (i.toTestFace.map q) = i.X (i.toTestFace.map q))
    (gi : ∀ q, G (i.toTestFace.map q) = i.Y (i.toTestFace.map q))
    (go : ∀ q, G (o.toTestFace.map q) = o.X (o.toTestFace.map q))
    (ho : ∀ q, H (o.toTestFace.map q) = o.Y (o.toTestFace.map q))
    [CompactSpace ↥K] {n : ℕ} {l : ℝ} (pl : 0 < l) (j : Jet K n)
    (agree : ∀ y : K, jetValue j y = H y) :
    ∀ᶠ x : SurfacePair in 𝓝 0,
      ∃ (P Q R : Space → Space),
        i.OnGraphs o l j (synthesis s x.1) (synthesis s x.2)
          (fun q => l⁻¹ • P (i.chart (synthesis s x.1) q))
          (fun q => l⁻¹ • Q (i.chart (synthesis s x.1) q))
          (fun q => l⁻¹ • Q (o.chart (synthesis s x.2) q))
          (fun q => l⁻¹ • R (o.chart (synthesis s x.2) q)) := by
  filter_upwards [realized_graphs i o hs pi po dom oi oo nest inside cf cg ch vf vg vh
    fi gi go ho] with x hx
  obtain ⟨S,P,Q,R,_,sk,nested,a,g,m,e⟩ := hx
  obtain ⟨v,er,ez,et,ew⟩ := a.toTrace sk nested pl j g m (fun q h => by
    rw [agree]
    exact e _ (a.dom.outside (mem_range_self q)).2)
  refine ⟨P,Q,R,?_⟩
  rw [i.chart_eq pi,o.chart_eq po]
  exact ⟨v,by rw [er,ez,i.chart_eq pi]; rfl,by rw [et,ew,o.chart_eq po]; rfl⟩

theorem continued_incident_graphs (i o : CurvedFace) {s : ℕ} (hs : 19 ≤ s) (pi : ∀ a b, 0 < i.R a b)
    (po : ∀ a b, 0 < o.R a b) {K U V : Set Space}
    (dom : Stress.StackDomains i.R i.z o.R o.z U V K)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (inside : closure (core o.R o.z) ⊆ interior K)
    {F G H : Space → Space}
    (cf : RegularOnSupport (closure (core i.R i.z)) (interior K) F)
    (cg : RegularOnSupport (closure (core o.R o.z) \ core i.R i.z) (interior K) G)
    (ch : ContDiffOn ℝ 14 H (interior K))
    (vf : ∀ x ∈ core i.R i.z ∩ interior K, fieldCurl F x = 0 ∧ fieldDiv F x = 0)
    (vg : ∀ x ∈ (core o.R o.z \ core i.R i.z) ∩ interior K, fieldCurl G x = 0 ∧ fieldDiv G x = 0)
    {Ω : Set Space} (op : IsOpen Ω) (ext : (core o.R o.z)ᶜ ⊆ Ω)
    (vh : ∀ x ∈ Ω ∩ interior K, fieldCurl H x = 0 ∧ fieldDiv H x = 0)
    (fi : ∀ q, F (i.toTestFace.map q) = i.X (i.toTestFace.map q))
    (gi : ∀ q, G (i.toTestFace.map q) = i.Y (i.toTestFace.map q))
    (go : ∀ q, G (o.toTestFace.map q) = o.X (o.toTestFace.map q))
    (ho : ∀ q, H (o.toTestFace.map q) = o.Y (o.toTestFace.map q))
    [CompactSpace ↥K] {n : ℕ} {l : ℝ} (pl : 0 < l) (j : Jet K n)
    (base : HarmonicSide Ω) (mb : MemLp base.Y 2 (volume.restrict Ω))
    (agree : ∀ y : K, (y : Space) ∈ Ω → jetValue j y + base.Y y = H y) :
    ∀ᶠ x : SurfacePair in 𝓝 0,
      ∃ (P Q R : Space → Space),
        i.OnGraphs o l j (synthesis s x.1) (synthesis s x.2)
          (fun q => l⁻¹ • P (i.chart (synthesis s x.1) q))
          (fun q => l⁻¹ • Q (i.chart (synthesis s x.1) q))
          (fun q => l⁻¹ • Q (o.chart (synthesis s x.2) q))
          (fun q => l⁻¹ • R (o.chart (synthesis s x.2) q)) := by
  filter_upwards [collar_graphs i o hs pi po dom oi oo nest inside cf cg ch vf vg op ext vh
    fi gi go ho] with x hx
  obtain ⟨S,P,Q,R,_,sk,nested,a,sub,g,m,e⟩ := hx
  obtain ⟨w,mw,ewy⟩ := add_reference sub base g mb m
  obtain ⟨v,er,ez,et,ew⟩ := a.toTrace sk nested pl j w mw (fun q h => by
    have mem := sub (show Forms.torusMap (o.movedR s x.2) (o.movedZ s x.2) q ∈
        (core (o.movedR s x.2) (o.movedZ s x.2))ᶜ from
      fun u => pathComponentIn_subset u (mem_range_self q))
    rw [ewy,Pi.add_apply,← add_assoc,agree ⟨_,h⟩ mem]
    exact e _ (a.dom.outside (mem_range_self q)).2)
  refine ⟨P,Q,R,?_⟩
  rw [i.chart_eq pi,o.chart_eq po]
  exact ⟨v,by rw [er,ez,i.chart_eq pi]; rfl,by rw [et,ew,o.chart_eq po]; rfl⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
