/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphLocalGraphs
public import PlasmaLean.Design.CircularMovingGraphIncident
public import PlasmaLean.Design.CircularMovingOrbitTraceStack

/-! # Simultaneous exterior realization and sharp physical traces -/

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

theorem sharp_incident_graphs (i o : CurvedFace) (pi : ∀ a b, 0 < i.R a b)
    (po : ∀ a b, 0 < o.R a b) {K U V : Set Space}
    (dom : Stress.StackDomains i.R i.z o.R o.z U V K)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (inside : closure (core o.R o.z) ⊆ interior K)
    {F G H : Space → Space}
    (cf : Reference19 (closure (core i.R i.z)) (interior K) F)
    (cg : Reference19 (closure (core o.R o.z) \ core i.R i.z) (interior K) G)
    (ch : Reference19 (core o.R o.z)ᶜ (interior K) H)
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
      ∃ (Ψ : Space ≃ₜ Space) (P Q R : Space → Space), RegularMove Ψ ∧
        movedPoint Ψ i = i.chart (synthesis 19 x.1) ∧ movedPoint Ψ o = o.chart (synthesis 19 x.2) ∧
        SharpPhysical Ψ i F P ∧ SharpPhysical Ψ i G Q ∧
        SharpPhysical Ψ o G Q ∧ SharpPhysical Ψ o H R ∧
        i.OnGraphs o l j (synthesis 19 x.1) (synthesis 19 x.2)
          (fun q => l⁻¹ • P (i.chart (synthesis 19 x.1) q))
          (fun q => l⁻¹ • Q (i.chart (synthesis 19 x.1) q))
          (fun q => l⁻¹ • Q (o.chart (synthesis 19 x.2) q))
          (fun q => l⁻¹ • R (o.chart (synthesis 19 x.2) q)) := by
  obtain ⟨D,L,cp,sub,_,c,fix,shift,_,_,_,_,_,_,_,t₁,t₂,t₃,t₄,ev⟩ :=
    graph_stack_classical i o (s := 19) le_rfl pi po dom oi oo nest inside cf.regular cg.regular
      ch.regular vf vg vh fi gi go ho
  have prim := eventual_transport_primitive D cp c.continuous fix dom.oo.isClosed_compl
    (H := I) ⟨interior K,isOpen_interior,inter_subset_right.trans sub,
      ci',fun y m => (vi y m).1⟩
  have axis : circle 0 ∈ core i.R i.z := by
    obtain ⟨δ,pδ,go'⟩ := oi
    exact mem_pathComponentIn_self
      (pathComponentIn_nonempty_iff.mp ⟨_,(go' _ ⟨half_pos pδ,half_lt_self pδ⟩ 0).1⟩)
  have sep : Disjoint (range i.toTestFace.map) (range o.toTestFace.map) := by
    apply disjoint_left.mpr
    intro p hp
    have m : p ∈ closure (core i.R i.z) := by
      rw [i.closure_core_eq oi]
      exact .inr hp
    exact pathComponentIn_subset (nest m)
  have ax := nest (subset_closure axis)
  obtain ⟨wi,wo⟩ := weak_cross_shell i o oi oo axis dom.ci dom.co nest
  filter_upwards [ev,prim,shift.stack cp c fix oi oo nest sub cf cg ch t₁ t₂ t₃ t₄] with x ex pr sharp

  obtain ⟨Ψ,mov,h,⟨u,v,w,hu,hv,sol,_,S,P,Q,H',cs,win,inc,sk,p,q,r,ti,tj,tk,tl⟩,
    ci,co,ei,eo,dm,nested,_⟩ := ex
  have mi : movedPoint Ψ i = Forms.torusMap (i.movedR 19 x.1) (i.movedZ 19 x.1) := by
    exact (show movedPoint Ψ i = _ from funext ci).trans (i.chart_eq pi _)
  have mo : movedPoint Ψ o = Forms.torusMap (o.movedR 19 x.2) (o.movedZ 19 x.2) := by
    exact (show movedPoint Ψ o = _ from funext co).trans (o.chart_eq po _)
  rw [ei,eo] at nested
  have vac := h.local_vacuum i o dm oo mi mo ei eo inc p q r ti tj tk tl
  obtain ⟨ζ,cz,kz,dz⟩ := pr Ψ mov h
  have sk' : interior S ⊆ interior K := interior_subset.trans sk
  have result := relative_realization D o oo dom.co dom.oo h cp fix mov sol win inc a ma base r
    ((ci'.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).mono sk')
    (fun y m => (vi y (sk' m.2)).2) cz kz dz
  rw [image_compl_eq Ψ.bijective,eo] at result
  obtain ⟨g,m,e⟩ := result
  obtain ⟨z₁,z₂,z₃,z₄⟩ := sharp u v w hu hv sol
  obtain ⟨b₁,b₂,b₃,b₄⟩ := h.sharp_physical i o oi oo dom.ci dom.co nest inside inc
    cf cg ch vf vg vh (z₁.realized (weak_cross_core i o oi axis dom.ci) sep.symm)
    (z₂.realized wi sep.symm) (z₃.realized wo sep)
    (z₄.realized (weak_cross_exterior o i oo ax dom.co) sep) p q r
  obtain ⟨tr,er,ez,et,ew⟩ := vac.toTrace sk nested pl j g m (fun y hy => by
    rw [agree]
    exact e _ (vac.dom.outside (mem_range_self y)).2)
  refine ⟨Ψ,P,Q,H',h,funext ci,funext co,b₁,b₂,b₃,b₄,?_⟩
  rw [i.chart_eq pi,o.chart_eq po]
  exact ⟨tr,by rw [er,ez,i.chart_eq pi]; rfl,by rw [et,ew,o.chart_eq po]; rfl⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
