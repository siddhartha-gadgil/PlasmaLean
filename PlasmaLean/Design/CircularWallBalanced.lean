/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallSlabLimit
public import PlasmaLean.Design.CircularWallCurvedEndpoints

/-! # Unscaled pressure balance on both faces of a curved stack -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open Stress PhaseData

private theorem balanced_of_trace {i : CurvedFace} {K : Map3} {F G : Space → Space}
    {U V : Set Space} {u y r β : ℝ}
    (vf : VacuumField U F) (vg : VacuumField V G) (sub : range K ⊆ U ∩ V)
    (hx : i.X = F) (hy : i.Y = G) (ran : range i.toTestFace.map = range K)
    (tr : WindingTrace K (F ∘ K) u y r β) (val : ∀ q, G (K q) = tr.X q) :
    i.Balanced u := by
  subst F G
  refine ⟨U,V,vf,vg,?_⟩
  intro q
  have hit : i.toTestFace.map q ∈ range K := ran ▸ mem_range_self q
  refine ⟨(sub hit).1,(sub hit).2,?_⟩
  obtain ⟨p,hp⟩ := hit
  rw [← hp,val,tr.jump,Function.comp_apply,add_sub_cancel_left]

theorem CurvedStack.balanced {R z S w : ℝ → ℝ → ℝ} {V : Set Space}
    {F G : Space → Space} {L μ P Q H x b u y r β : ℝ}
    (s : CurvedStack R z S w V (L • F) G L μ P Q H x b)
    (pl : 0 < L) (pm : 0 < μ) (hq : H < Q) {i : CurvedFace}
    (hx : i.X = F) (hy : i.Y = G) (ran : range i.toTestFace.map = range (torusMap R z))
    (tr : WindingTrace (torusMap R z) (F ∘ torusMap R z) u y r β)
    (val : ∀ q, G (torusMap R z q) = tr.X q) :
    i.Balanced u ∧ ∃ (o : CurvedFace) (t : ℝ) (W : Space → Space),
      0 < t ∧ L^2*t = μ*(Q-H) ∧ o.X = G ∧ o.Y = W ∧ o.ω = x ∧
      range o.toTestFace.map = range (torusMap S w) ∧ o.Balanced t ∧
      (∀ φ, meridional (torusMap S w) (L • W) φ = L*(2*π*b)) ∧
      o.toTestFace.Realizes (torusMap S w) G W x o.lower := by
  obtain ⟨δ,W,_,d,vf,vg,vw,per,⟨t,k,_,eq,out,vo⟩,_,_,⟨o,ox,oy,ow,ro,real⟩,_⟩ := s
  have vac {U : Set Space} {Y : Space → Space} (v : VacuumField U (L • Y)) :
      VacuumField U Y := by
    simpa only [inv_smul_smul₀ pl.ne'] using v.smul L⁻¹
  have pt : 0 < t := pos_of_mul_pos_right (eq.symm ▸ mul_pos pm (sub_pos.mpr hq)) (sq_nonneg L)
  exact ⟨balanced_of_trace (vac vf) (vac vg) d.inside hx hy ran tr val,
    o,t,W,pt,eq,ox,oy,ow,ro,balanced_of_trace (vac vg) (vac vw) d.outside ox oy ro out vo,per,real⟩

end PlasmaLean.Circular.Construction.Flow.Persist
