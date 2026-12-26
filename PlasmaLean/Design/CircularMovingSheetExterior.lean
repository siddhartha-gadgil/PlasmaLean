/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSheetPaste
public import PlasmaLean.Design.CircularStackLongitudeDecaySide

/-! # The exterior field of the plasma sheet extends through the plasma face -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.CurvedFace
open CoilControl SmoothBoundary PhaseData
open scoped RealInnerProductSpace

variable (i : CurvedFace)

open Newtonian

open Metric

open scoped Classical

theorem shell_exterior {U : Set Space} {S w : ℝ → ℝ → ℝ} {L β : ℝ}
    (out : i.Outward (core i.R i.z)) (pos : ∀ a u, 0 < i.R a u)
    (thin : ∀ x ∈ closure (core i.R i.z), infDist x mirrorAxis < 1)
    (vac : VacuumField U (L • i.Y)) (zero : poloidalPeriod (L • i.Y) i.R i.z 0 = 0)
    (shell : WallShell i.toClockFace U S w)
    (emb : EmbeddedTorus S w) (an : AnalyticOnNhd ℝ (torusMap S w) univ)
    (tor : FieldTorus (L • i.Y) S w β) :
    ∃ s : CurvedFace, s.R = S ∧ s.z = w ∧
      let B := L • i.Y
      let H := s.terminatingField B
      VacuumField (range s.toTestFace.map)ᶜ H ∧
      EqOn B (H - i.terminatingField B) (i.annulus s) ∧
      ∃ a : HarmonicSide (core i.R i.z)ᶜ, MemLp a.Y 2 volume ∧
        EqOn a.Y (B-H) (range i.toTestFace.map) ∧
        EqOn a.Y (-i.terminatingField B) (closure (core i.R i.z))ᶜ := by
  obtain ⟨s,rs,zs,os,ci,cs,axis,nest,sub,mi,ms,ti,ts⟩ := i.sheet_shell out shell emb an tor
  let B := L • i.Y
  let H := s.terminatingField B
  let G := i.terminatingField B
  obtain ⟨vh,_⟩ := s.terminating_vacuum vac ms
  obtain ⟨vg,R,C,_,_,dec⟩ := i.terminating_vacuum vac mi
  have split := s.sheet_split i out os ci cs axis nest vac sub ti ts
  refine ⟨s,rs,zs,vh,split,?_⟩
  let D := U ∩ core s.R s.z
  let E := (closure (core i.R i.z))ᶜ
  have od : IsOpen D := vac.isOpen.inter
    (s.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _)
  have oe : IsOpen E := isClosed_closure.isOpen_compl
  have sh : core s.R s.z ⊆ (range s.toTestFace.map)ᶜ := pathComponentIn_subset
  have sg : E ⊆ (range i.toTestFace.map)ᶜ := compl_subset_compl.mpr (by
    rw [i.closure_core_eq out]
    exact subset_union_right)
  have vd : VacuumField D (B-H) := by
    simpa only [neg_one_smul,sub_eq_add_neg] using (vac.mono od inter_subset_left).add
      ((vh.mono od (inter_subset_right.trans sh)).smul (-1))
  have ve : VacuumField E (-G) := by
    simpa only [neg_one_smul] using (vg.mono oe sg).smul (-1)
  have eq : EqOn (B-H) (-G) (D ∩ E) := by
    intro x hx
    have e : B x = H x - G x := split ⟨hx.1.2,hx.2⟩
    simp only [Pi.sub_apply,Pi.neg_apply,e]
    abel
  obtain ⟨F,vf,ed,ee⟩ := paste_vacuum vd ve eq
  have su : (core i.R i.z)ᶜ ⊆ D ∪ E := by
    intro x hx
    by_cases h : x ∈ closure (core i.R i.z)
    · exact Or.inl ⟨sub ⟨subset_closure (nest h),hx⟩,nest h⟩
    exact Or.inr h
  have mc : range i.toTestFace.map ⊆ closure (core i.R i.z) := by
    rw [i.closure_core_eq out]
    exact subset_union_right
  have mh := nest.trans sh
  have ph := core_poloidal i out axis ci pos
    (fun x hx => tube_domain (thin x hx) (le_refl (infDist x mirrorAxis))) vh mh
  have ef := ed.mono (subset_inter mi (mc.trans nest))
  have pf := i.residual_period vac vh mi (mc.trans mh) ef zero ph
  obtain ⟨M,bnd⟩ := ci.isBounded.exists_norm_le
  have decay (x : Space) (hx : max M R < ‖x‖) : ‖F x‖ ≤ C * ‖x‖ ^ (-3 : ℝ) := by
    obtain ⟨mx,rx⟩ := max_lt_iff.mp hx
    rw [ee (show x ∈ E from fun h => mx.not_ge (bnd x h)),Pi.neg_apply,norm_neg]
    exact dec x rx
  obtain ⟨a,ea,ma⟩ := i.exterior_normalized out ci vf su pos thin pf decay
  exact ⟨a,ma,(ea.mono (by intro x hx h; exact pathComponentIn_subset h hx)).trans ef,
    (ea.mono (compl_subset_compl.mpr subset_closure)).trans ee⟩

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
