/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallBulkShellEndpoints

/-! # Pressure balance and a common neighborhood from a winding trace -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


theorem CurvedFace.balance_trace (i : CurvedFace) {U V : Set Space}
    (vx : VacuumField U i.X) (vy : VacuumField V i.Y)
    {K : Map3} (ran : range i.toTestFace.map = range K)
    (su : range K ⊆ U) (sv : range K ⊆ V) {t x r b : ℝ}
    (tr : WindingTrace K (i.X ∘ K) t x r b) (e : ∀ q, i.Y (K q) = tr.X q) :
    i.Balanced t := by
  refine ⟨U,V,vx,vy,?_⟩
  intro q
  have hit : i.toTestFace.map q ∈ range K := ran ▸ mem_range_self q
  refine ⟨su hit,sv hit,?_⟩
  obtain ⟨p,hp⟩ := hit
  rw [← hp,e,tr.jump,Function.comp_apply,add_sub_cancel_left]

theorem CurvedFace.Balanced.ambient {i : CurvedFace} {t : ℝ} (h : i.Balanced t) :
    ∃ U : Set Space, IsOpen U ∧ range i.toTestFace.map ⊆ U ∧
      ContinuousOn i.X U ∧ ContinuousOn i.Y U := by
  obtain ⟨U,V,vx,vy,mem⟩ := h
  refine ⟨U ∩ V,vx.isOpen.inter vy.isOpen,?_,vx.contDiffOn.continuousOn.mono inter_subset_left,
    vy.contDiffOn.continuousOn.mono inter_subset_right⟩
  rintro _ ⟨q,rfl⟩
  exact ⟨(mem q).1,(mem q).2.1⟩

end PlasmaLean.Circular.Construction.Flow.Persist
