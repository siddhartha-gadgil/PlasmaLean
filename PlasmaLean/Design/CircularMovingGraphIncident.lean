/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphLocalGraphs
public import PlasmaLean.Design.CircularMovingGraphRelativeRealization

/-! # Graph traces with a reference correction on the closed exterior -/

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

theorem relative_graphs (i o : CurvedFace) {s : ℕ} (hs : 19 ≤ s) (pi : ∀ a b, 0 < i.R a b)
    (po : ∀ a b, 0 < o.R a b) {K U V : Set Space}
    (dom : Stress.StackDomains i.R i.z o.R o.z U V K)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (inside : closure (core o.R o.z) ⊆ interior K)
    {F G H : Space → Space}
    (cf : RegularOnSupport (closure (core i.R i.z)) (interior K) F)
    (cg : RegularOnSupport (closure (core o.R o.z) \ core i.R i.z) (interior K) G)
    (ch : RegularOnSupport (core o.R o.z)ᶜ (interior K) H)
    {I : Space → Space} (ci' : ContDiffOn ℝ 2 I (interior K))
    (vi : ∀ x ∈ interior K, fieldCurl I x = 0 ∧ fieldDiv I x = 0)
    (a : HarmonicSide (core o.R o.z)ᶜ)
    (ma : MemLp a.Y 2 (volume.restrict (core o.R o.z)ᶜ))
    (base : EqOn H (I + a.Y) (core o.R o.z)ᶜ)
    (vf : ∀ x ∈ core i.R i.z ∩ interior K, fieldCurl F x = 0 ∧ fieldDiv F x = 0)
    (vg : ∀ x ∈ (core o.R o.z \ core i.R i.z) ∩ interior K, fieldCurl G x = 0 ∧ fieldDiv G x = 0)
    (vh : ∀ x ∈ (core o.R o.z)ᶜ ∩ interior K, fieldCurl H x = 0 ∧ fieldDiv H x = 0)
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
          ∀ y ∈ interior S, I y + g.Y y = H' y := by
  obtain ⟨D,L,cp,sub,_,c,fix,_,_,_,_,_,_,_,_,_,_,_,_,ev⟩ :=
    graph_stack_classical i o hs pi po dom oi oo nest inside cf cg
      ch vf vg vh fi gi go ho
  have prim := eventual_transport_primitive D cp c.continuous fix dom.oo.isClosed_compl
    (H := I) ⟨interior K,isOpen_interior,inter_subset_right.trans sub,
      ci',fun y m => (vi y m).1⟩
  filter_upwards [ev,prim] with x ex pr
  obtain ⟨Ψ,mov,h,⟨u,v,w,_,_,sol,_,S,P,Q,H',cs,win,inc,sk,p,q,r,ti,tj,tk,tl⟩,
    ci,co,ei,eo,dm,nested,_⟩ := ex
  have mi : movedPoint Ψ i = Forms.torusMap (i.movedR s x.1) (i.movedZ s x.1) := by
    exact (show movedPoint Ψ i = _ from funext ci).trans (i.chart_eq pi _)
  have mo : movedPoint Ψ o = Forms.torusMap (o.movedR s x.2) (o.movedZ s x.2) := by
    exact (show movedPoint Ψ o = _ from funext co).trans (o.chart_eq po _)
  rw [ei,eo] at nested
  refine ⟨S,P,Q,H',cs,sk,nested,h.local_vacuum i o dm oo mi mo ei eo inc p q r ti tj tk tl,?_⟩
  obtain ⟨ζ,cz,kz,dz⟩ := pr Ψ mov h
  have sk' : interior S ⊆ interior K := interior_subset.trans sk
  have result := relative_realization D o oo dom.co dom.oo h cp fix mov sol win inc a ma base r
    ((ci'.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).mono sk')
    (fun y m => (vi y (sk' m.2)).2) cz kz dz
  rw [image_compl_eq Ψ.bijective,eo] at result
  exact result

theorem incident_graphs (i o : CurvedFace) {s : ℕ} (hs : 19 ≤ s) (pi : ∀ a b, 0 < i.R a b)
    (po : ∀ a b, 0 < o.R a b) {K U V : Set Space}
    (dom : Stress.StackDomains i.R i.z o.R o.z U V K)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (inside : closure (core o.R o.z) ⊆ interior K)
    {F G H : Space → Space}
    (cf : RegularOnSupport (closure (core i.R i.z)) (interior K) F)
    (cg : RegularOnSupport (closure (core o.R o.z) \ core i.R i.z) (interior K) G)
    (ch : RegularOnSupport (core o.R o.z)ᶜ (interior K) H)
    {I : Space → Space} (ci' : ContDiffOn ℝ 2 I (interior K))
    (vi : ∀ x ∈ interior K, fieldCurl I x = 0 ∧ fieldDiv I x = 0)
    (a : HarmonicSide (core o.R o.z)ᶜ)
    (ma : MemLp a.Y 2 (volume.restrict (core o.R o.z)ᶜ))
    (base : EqOn H (I + a.Y) (core o.R o.z)ᶜ)
    (vf : ∀ x ∈ core i.R i.z ∩ interior K, fieldCurl F x = 0 ∧ fieldDiv F x = 0)
    (vg : ∀ x ∈ (core o.R o.z \ core i.R i.z) ∩ interior K, fieldCurl G x = 0 ∧ fieldDiv G x = 0)
    (vh : ∀ x ∈ (core o.R o.z)ᶜ ∩ interior K, fieldCurl H x = 0 ∧ fieldDiv H x = 0)
    (fi : ∀ q, F (i.toTestFace.map q) = i.X (i.toTestFace.map q))
    (gi : ∀ q, G (i.toTestFace.map q) = i.Y (i.toTestFace.map q))
    (go : ∀ q, G (o.toTestFace.map q) = o.X (o.toTestFace.map q))
    (ho : ∀ q, H (o.toTestFace.map q) = o.Y (o.toTestFace.map q))
    [CompactSpace ↥K] {n : ℕ} {l : ℝ} (pl : 0 < l) (j : Jet K n)
    (agree : ∀ y : K, jetValue j y = I y) :
    ∀ᶠ x : SurfacePair in 𝓝 0,
      ∃ (P Q R : Space → Space),
        i.OnGraphs o l j (synthesis s x.1) (synthesis s x.2)
          (fun q => l⁻¹ • P (i.chart (synthesis s x.1) q))
          (fun q => l⁻¹ • Q (i.chart (synthesis s x.1) q))
          (fun q => l⁻¹ • Q (o.chart (synthesis s x.2) q))
          (fun q => l⁻¹ • R (o.chart (synthesis s x.2) q)) := by
  filter_upwards [relative_graphs i o hs pi po dom oi oo nest inside cf cg ch ci' vi a ma base vf vg vh
    fi gi go ho] with x hx
  obtain ⟨S,P,Q,R,_,sk,nested,a,g,m,e⟩ := hx
  obtain ⟨v,er,ez,et,ew⟩ := a.toTrace sk nested pl j g m (fun q h => by
    rw [agree]
    exact e _ (a.dom.outside (mem_range_self q)).2)
  refine ⟨P,Q,R,?_⟩
  rw [i.chart_eq pi,o.chart_eq po]
  exact ⟨v,by rw [er,ez,i.chart_eq pi]; rfl,by rw [et,ew,o.chart_eq po]; rfl⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
