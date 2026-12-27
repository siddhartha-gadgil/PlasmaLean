/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCompactMotion
public import PlasmaLean.Design.CircularMovingGraphWallPull

/-! # Ambient wall lifts with uniform distortion control -/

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
variable {i o : CurvedFace} {l μ p q : ℝ} {U V D : Set Space}

theorem ReferenceStack.wall_motion (r : ReferenceStack i o l μ p q U V D)
    {K : Set Space} (ck : IsClosed K)
    (ki : Disjoint K (range i.toTestFace.map)) (ko : Disjoint K (range o.toTestFace.map))
    {C : ℝ} (hc : 1 < C) :
    ∃ (F : SurfacePair →ₗ[ℝ] (Space → Space)) (L : Set Space),
    IsCompact L ∧ Disjoint K L ∧ ContDiff ℝ 15 (fun p : SurfacePair × Space => F p.1 p.2) ∧
    (∀ x y, y ∉ L → F x y = 0) ∧
    ∀ᶠ x in 𝓝 (0 : SurfacePair), ∃ Ψ : Space ≃ₜ Space, RegularMove Ψ ∧
      (∀ y, Ψ y = y + F x y) ∧
      (∀ y, |(fderiv ℝ Ψ y).det| * ‖(fderiv ℝ Ψ y).inverse‖^2 ≤ C) ∧
      EqOn Ψ id K ∧ Ψ (circle 0) = circle 0 ∧
      (∀ z, Ψ (i.toTestFace.map z) = i.chart (synthesis 19 x.1) z) ∧
      (∀ z, Ψ (o.toTestFace.map z) = o.chart (synthesis 19 x.2) z) ∧
      Ψ '' core i.R i.z = core (i.movedR 19 x.1) (i.movedZ 19 x.1) ∧
      Ψ '' core o.R o.z = core (o.movedR 19 x.2) (o.movedZ 19 x.2) := by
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
  refine ⟨F,L,cp,dis.mono_left subset_union_left,c,fix,?_⟩
  filter_upwards [graph_diffeo F cp fix (c.of_le (by norm_num)),
    graph_orientation F cp (c.of_le (by norm_num)) fix,
    graph_distortion F cp (c.of_le (by norm_num)) fix hc] with x ex ox bx
  obtain ⟨Ψ,mov,_,_⟩ := ex
  have eq : ⇑Ψ = fun y => y + F x y := funext mov
  have stays : EqOn Ψ id (K ∪ {circle 0}) := by
    intro y m
    rw [mov,fix _ _ (disjoint_left.mp dis m),add_zero,id_eq]
  refine ⟨Ψ,⟨?_,?_,?_⟩,mov,bx Ψ mov,stays.mono subset_union_left,stays (Or.inr rfl),
    fun z => (mov _).trans (fg x z).1,fun z => (mov _).trans (fg x z).2,?_,?_⟩
  · rw [eq]
    exact contDiff_id.add (c.comp (contDiff_const.prodMk contDiff_id))
  · rw [eq]
    exact fun y => (ox y).1
  · rw [eq]
    exact fun y => (ox y).2

  · apply (carry_graph_core i Ψ (stays (Or.inr rfl)) ?_).1
    intro z
    rw [mov,(fg x z).1,i.chart_eq r.pi]
    rfl
  · apply (carry_graph_core o Ψ (stays (Or.inr rfl)) ?_).1
    intro z
    rw [mov,(fg x z).2,o.chart_eq r.po]
    rfl

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
