/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallExtendGraph

/-! # Simultaneous extension of two graph deformations inside a fixed wall -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

namespace CurvedFace
variable (i o : CurvedFace)

theorem extend_both {Ω : Set Space} (op : IsOpen Ω)
    (si : range i.toTestFace.map ⊆ Ω) (so : range o.toTestFace.map ⊆ Ω)
    (dis : Disjoint (range i.toTestFace.map) (range o.toTestFace.map)) :
    ∃ d : ℝ, 0 < d ∧ ∀ v w : Label, Continuous v → Continuous w →
    i.Descends v → o.Descends w → (∀ q, |v q| < d) → (∀ q, |w q| < d) →
    ∃ Φ : Space ≃ₜ Space, (∀ q, Φ (i.toTestFace.map q) = i.tube (v q,q)) ∧
      (∀ q, Φ (o.toTestFace.map q) = o.tube (w q,q)) ∧
      (∀ x ∉ Ω, Φ x = x) ∧ ∀ ε : ℝ, 0 < ε → (∀ q, |v q| < ε) →
        (∀ q, |w q| < ε) → ∀ x, dist (Φ x) x < ε := by
  obtain ⟨U,V,ou,ov,ui,vo,dj⟩ := normal_separation
    i.emb.periodicTorus.isCompact_range_torusMap.isClosed
    o.emb.periodicTorus.isCompact_range_torusMap.isClosed dis
  obtain ⟨a,pa,inside⟩ := i.extend_graph (ou.inter op) (subset_inter ui si)
  obtain ⟨b,pb,outside⟩ := o.extend_graph (ov.inter op) (subset_inter vo so)
  refine ⟨min a b,lt_min pa pb,?_⟩
  intro v w cv cw dv dw sv sw
  obtain ⟨F,fi,off,small⟩ := inside v cv dv (fun q => (lt_min_iff.mp (sv q)).1)
  obtain ⟨G,go,fix,near⟩ := outside w cw dw (fun q => (lt_min_iff.mp (sw q)).2)
  have left (x) (hx : x ∈ U) : G (F x) = F x := by
    apply fix
    intro h
    have e := off (F x) (fun m => disjoint_left.mp dj m.1 h.1)
    exact disjoint_left.mp dj ((F.injective e).symm ▸ hx) h.1
  refine ⟨F.trans G,?_,?_,?_,?_⟩
  · intro q
    exact (left _ (ui (mem_range_self q))).trans (fi q)
  · intro q
    change G (F _) = _
    rw [off (o.toTestFace.map q) (fun m => disjoint_left.mp dj m.1 (vo (mem_range_self q))),go]
  · intro x hx
    exact (congrArg G (off x fun m => hx m.2)).trans (fix x fun m => hx m.2)
  intro ε pe hv hw x
  change dist (G (F x)) x < ε
  by_cases h : x ∈ U
  · rw [left x h]
    exact small ε pe hv x
  rw [off x (fun m => h m.1)]
  exact near ε pe hw x

end CurvedFace

end Persist

end PlasmaLean.Circular.Construction.Flow
