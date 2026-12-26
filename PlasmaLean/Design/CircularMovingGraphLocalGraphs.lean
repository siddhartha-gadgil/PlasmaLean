/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphLocalBalance

/-! # Local vacuum realization on prescribed small graphs -/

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

theorem local_graphs (i o : CurvedFace) {s : ℕ} (hs : 19 ≤ s) (pi : ∀ a b, 0 < i.R a b)
    (po : ∀ a b, 0 < o.R a b) {K U V : Set Space}
    (dom : Stress.StackDomains i.R i.z o.R o.z U V K)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (inside : closure (core o.R o.z) ⊆ interior K)
    {F G H : Space → Space}
    (cf : RegularOnSupport (closure (core i.R i.z)) (interior K) F)
    (cg : RegularOnSupport (closure (core o.R o.z) \ core i.R i.z) (interior K) G)
    (ch : RegularOnSupport (core o.R o.z)ᶜ (interior K) H)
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
          S P Q H' := by
  obtain ⟨D,L,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ev⟩ :=
    graph_stack_classical i o hs pi po dom oi oo nest inside cf cg ch vf vg vh fi gi go ho
  filter_upwards [ev] with x ex
  obtain ⟨Ψ,_,h,⟨u,v,w,_,_,_,_,S,P,Q,H',cs,_,inc,sk,p,q,r,ti,tj,tk,tl⟩,
    ci,co,ei,eo,dm,nested,_⟩ := ex
  have mi : movedPoint Ψ i = Forms.torusMap (i.movedR s x.1) (i.movedZ s x.1) := by
    exact (show movedPoint Ψ i = _ from funext ci).trans (i.chart_eq pi _)
  have mo : movedPoint Ψ o = Forms.torusMap (o.movedR s x.2) (o.movedZ s x.2) := by
    exact (show movedPoint Ψ o = _ from funext co).trans (o.chart_eq po _)
  rw [ei,eo] at nested
  exact ⟨S,P,Q,H',cs,sk,nested,h.local_vacuum i o dm oo mi mo ei eo inc p q r ti tj tk tl⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
