/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphNearTraces
public import PlasmaLean.Design.CircularMovingGraphExtensionOrder
public import PlasmaLean.Design.CircularMovingGraphReferenceStack

/-! # Preserving compact subsets of the plasma under graph perturbations -/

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


open Frequency



open Stress Fields.CylAlgebra

open TraceProduct

theorem carry_graph_core (i : CurvedFace) (Φ : Space ≃ₜ Space) (base : Φ (circle 0) = circle 0)
    {R z : ℝ → ℝ → ℝ}
    (face : ∀ q, Φ (i.toTestFace.map q) = Forms.torusMap R z q) :
    Φ '' core i.R i.z = core R z ∧
    Φ '' range i.toTestFace.map = range (Forms.torusMap R z) := by
  have surf : Φ '' range i.toTestFace.map = range (Forms.torusMap R z) := by
    rw [← range_comp,show Φ ∘ i.toTestFace.map = Forms.torusMap R z from funext face]
  refine ⟨?_,surf⟩
  have eq : Φ '' (range i.toTestFace.map)ᶜ = (range (Forms.torusMap R z))ᶜ := by
    rw [image_compl_eq Φ.bijective,surf]
  apply Subset.antisymm
  · rintro _ ⟨y,hy,rfl⟩
    change JoinedIn (range i.toTestFace.map)ᶜ (circle 0) y at hy
    have h := hy.map Φ.continuous.continuousOn
    rw [eq,base] at h
    exact h
  · intro y hy
    refine ⟨Φ.symm y,?_,Φ.apply_symm_apply y⟩
    change JoinedIn (range (Forms.torusMap R z))ᶜ (circle 0) y at hy
    have h := hy.map Φ.symm.continuous.continuousOn
    rw [← eq,image_image,Φ.symm_apply_eq.mpr base.symm] at h
    simp at h
    exact h

variable {i o : CurvedFace} {l μ p q : ℝ} {U V D : Set Space}

theorem ReferenceStack.graph_motion (r : ReferenceStack i o l μ p q U V D)
    {K : Set Space} (ck : IsClosed K)
    (ki : Disjoint K (range i.toTestFace.map)) (ko : Disjoint K (range o.toTestFace.map)) :
    ∀ᶠ x in 𝓝 (0 : SurfacePair), ∃ Ψ : Space ≃ₜ Space, RegularMove Ψ ∧
      EqOn Ψ id K ∧ Ψ (circle 0) = circle 0 ∧
      (∀ z, Ψ (i.toTestFace.map z) = i.chart (synthesis 19 x.1) z) ∧
      (∀ z, Ψ (o.toTestFace.map z) = o.chart (synthesis 19 x.2) z) := by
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
  filter_upwards [graph_diffeo F cp fix (c.of_le (by norm_num)),
    graph_orientation F cp (c.of_le (by norm_num)) fix] with x ex ox
  obtain ⟨Ψ,mov,_,_⟩ := ex
  have eq : ⇑Ψ = fun y => y + F x y := funext mov
  have stays : EqOn Ψ id (K ∪ {circle 0}) := by
    intro y m
    rw [mov,fix _ _ (disjoint_left.mp dis m),add_zero,id_eq]
  refine ⟨Ψ,⟨?_,?_,?_⟩,stays.mono subset_union_left,stays (Or.inr rfl),
    fun z => (mov _).trans (fg x z).1,fun z => (mov _).trans (fg x z).2⟩
  · rw [eq]
    exact contDiff_id.add (c.comp (contDiff_const.prodMk contDiff_id))
  · rw [eq]
    exact fun y => (ox y).1
  · rw [eq]
    exact fun y => (ox y).2

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
