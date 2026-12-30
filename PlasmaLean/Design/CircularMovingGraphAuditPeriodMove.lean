/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphCompactMotion
public import PlasmaLean.Design.CircularMovingGraphAuditPsi

/-! # Small coil motions in a specified pair of open collars -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Metric Harmonic Axis Fields CoilControl PhaseData SmoothBoundary
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical Topology

open PlasmaLean.Circular.Construction.Flow.Persist
open Stress Fields.QSRank SmoothBoundary Forms Control Newtonian
open InnerProductSpace Module Frequency CurvedFace
open scoped ContDiff Convolution
namespace PeriodAudit
open AmbientShift
variable {i o : CurvedFace} {l μ p q : ℝ} {U V D : Set Space}

structure Moves (i o : CurvedFace) (V₀ K : Set Space) (η : ℝ) (x : SurfacePair)
    (Ψ : Space ≃ₜ Space) : Prop where
  regular : RegularMove Ψ
  fixes : EqOn Ψ id K
  axis : Ψ (circle 0) = circle 0
  supported : ∃ L, IsCompact L ∧ L ⊆ V₀ ∧ EqOn Ψ id Lᶜ
  inner : ∀ z, Ψ (i.toTestFace.map z) = i.chart (synthesis 19 x.1) z
  outer : ∀ z, Ψ (o.toTestFace.map z) = o.chart (synthesis 19 x.2) z
  height : ‖x.1‖ + ‖x.2‖ < η
  jets : ∀ k ≤ 15, ∀ z, ‖iteratedFDeriv ℝ k (fun y => Ψ y - y) z‖ < η

theorem motions (r : ReferenceStack i o l μ p q U V D)
    {V₀ T : Set Space} (op : IsOpen V₀)
    (ai : range i.toTestFace.map ⊆ V₀) (ao : range o.toTestFace.map ⊆ V₀)
    (ct : IsClosed T)
    (ti : Disjoint T (range i.toTestFace.map)) (to' : Disjoint T (range o.toTestFace.map))
    {η : ℝ} (pe : 0 < η) :
    ∀ᶠ x in 𝓝 (0:SurfacePair), ∃ Ψ : Space ≃ₜ Space, Moves i o V₀ T η x Ψ := by
  let K := T ∪ V₀ᶜ
  have ck : IsClosed K := ct.union op.isClosed_compl
  have ki : Disjoint K (range i.toTestFace.map) :=
    disjoint_union_left.mpr ⟨ti,disjoint_left.mpr fun _ z w => z (ai w)⟩
  have ko : Disjoint K (range o.toTestFace.map) :=
    disjoint_union_left.mpr ⟨to',disjoint_left.mpr fun _ z w => z (ao w)⟩
  have axis : circle 0 ∈ core i.R i.z := by
    obtain ⟨δ,pδ,go⟩ := r.oi
    exact mem_pathComponentIn_self
      (pathComponentIn_nonempty_iff.mp ⟨_,(go _ ⟨half_pos pδ,half_lt_self pδ⟩ 0).1⟩)
  have sep : Disjoint (range i.toTestFace.map) (range o.toTestFace.map) := by
    have h : range i.toTestFace.map ⊆ closure (core i.R i.z) := by
      rw [i.closure_core_eq r.oi]
      exact subset_union_right
    exact disjoint_left.mpr fun _ m => pathComponentIn_subset (r.nest (h m))
  obtain ⟨F,L,cp,dis,c,fix,fg⟩ := i.pair_extension_order o (n := 15) (s := 19)
    (by norm_num) le_rfl r.pi r.po (ck.union (isClosed_singleton (x := circle 0)))
    (disjoint_union_left.mpr ⟨ki,disjoint_singleton_left.mpr (pathComponentIn_subset axis)⟩)
    (disjoint_union_left.mpr ⟨ko,disjoint_singleton_left.mpr
      (pathComponentIn_subset (r.nest (subset_closure axis)))⟩) sep
  obtain ⟨C,_,b⟩ := LiftAudit.uniform_bound (n:=15) c cp fix
  have norm : ∀ᶠ x in 𝓝 (0:SurfacePair), C*‖x‖ < η :=
    (continuousAt_const.mul continuousAt_id.norm).eventually (gt_mem_nhds (by simpa using pe))
  have height : ∀ᶠ x in 𝓝 (0:SurfacePair), ‖x.1‖+‖x.2‖ < η :=
    (continuousAt_fst.norm.add continuousAt_snd.norm).eventually (gt_mem_nhds (by simpa using pe))
  filter_upwards [graph_diffeo F cp fix (c.of_le (by norm_num)),
    graph_orientation F cp (c.of_le (by norm_num)) fix,norm,height] with x ex ox hx ht
  obtain ⟨Ψ,mov,_⟩ := ex
  have eq : ⇑Ψ = fun y => y + F x y := funext mov
  have stays : EqOn Ψ id Lᶜ := by
    intro y m
    rw [mov,fix _ _ m,add_zero,id_eq]
  have ok : L ⊆ V₀ := fun _ h => by_contra fun n =>
    disjoint_left.mp dis (Or.inl (Or.inr n)) h
  refine ⟨Ψ,⟨?_,?_,?_⟩,(fun _ h => stays (disjoint_left.mp dis (.inl (.inl h)))),
    stays (disjoint_left.mp dis (.inr rfl)),⟨L,cp,ok,stays⟩,
    fun z => (mov _).trans (fg x z).1,fun z => (mov _).trans (fg x z).2,ht,?_⟩
  · rw [eq]
    exact contDiff_id.add (c.comp (contDiff_const.prodMk contDiff_id))
  · rw [eq]
    exact fun y => (ox y).1
  · rw [eq]
    exact fun y => (ox y).2
  intro k j z
  rw [show (fun y => Ψ y - y) = F x by funext y; rw [mov,add_sub_cancel_left]]
  exact (b k j x z).trans_lt hx
end PeriodAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
