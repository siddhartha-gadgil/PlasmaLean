/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSheetReconstruction
public import PlasmaLean.Design.CircularMovingSheetShell

/-! # Physical splitting of the exterior vacuum collar -/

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

theorem sheet_congr {B C : Space → Space}
    (eq : EqOn B C (range i.toTestFace.map)) :
    i.terminatingField B = i.terminatingField C := by
  have same : i.terminatingCurrent B = i.terminatingCurrent C := by
    funext q
    unfold terminatingCurrent
    rw [eq (mem_range_self q)]
  unfold terminatingField
  rw [same]

theorem sheet_split (j : CurvedFace)
    (oj : j.Outward (core j.R j.z)) (oi : i.Outward (core i.R i.z))
    (cj : IsCompact (closure (core j.R j.z))) (ci : IsCompact (closure (core i.R i.z)))
    (axis : circle 0 ∈ core j.R j.z) (nest : closure (core j.R j.z) ⊆ core i.R i.z)
    {B : Space → Space} {U : Set Space} (vac : VacuumField U B)
    (sub : closure (core i.R i.z) \ core j.R j.z ⊆ U)
    (tj : TangentTrace j.R j.z B) (ti : TangentTrace i.R i.z B) :
    EqOn B (i.terminatingField B - j.terminatingField B) (j.annulus i) := by
  let D := closure (core i.R i.z) \ core j.R j.z
  have op : IsOpen (core j.R j.z) :=
    j.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have cp : IsCompact D := ci.of_isClosed_subset (isClosed_closure.sdiff op) sdiff_subset
  obtain ⟨C,c,_,eq⟩ := cut_regular cp vac.isOpen sub (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    (vac.contDiffOn.of_le (by norm_num))
  have ec : EqOn C B D := fun x hx => (eq x hx).eq_of_nhds
  have ej : EqOn C B (range j.toTestFace.map) := by
    apply ec.mono
    intro x hx
    have h : x ∈ closure (core j.R j.z) := by rw [j.closure_core_eq oj]; exact Or.inr hx
    exact ⟨subset_closure (nest h),fun m => pathComponentIn_subset m hx⟩
  have ei : EqOn C B (range i.toTestFace.map) := by
    apply ec.mono
    intro x hx
    have h : x ∈ closure (core i.R i.z) := by rw [i.closure_core_eq oi]; exact Or.inr hx
    exact ⟨h,fun m => pathComponentIn_subset (nest (subset_closure m)) hx⟩
  have inc : core i.R i.z \ core j.R j.z ⊆ D := fun _ h => ⟨subset_closure h.1,h.2⟩
  rw [← i.sheet_congr ei,← j.sheet_congr ej]
  refine (ec.symm.mono (show j.annulus i ⊆ D from fun _ h =>
    ⟨subset_closure h.1,fun m => h.2 (subset_closure m)⟩)).trans
      (i.annular_representation j oj oi cj ci axis nest c ?_ ?_ ?_ ?_)
  · intro x hx
    rw [fieldDiv,(eq x (inc hx)).fderiv_eq]
    exact vac.div_eq_zero x (sub (inc hx))
  · intro x hx
    rw [fieldCurl,(eq x (inc hx)).fderiv_eq]
    exact vac.curl_eq_zero x (sub (inc hx))
  · intro q
    obtain ⟨v,hv⟩ := tj q
    exact ⟨v,hv.trans (ej (mem_range_self q)).symm⟩
  · intro q
    obtain ⟨v,hv⟩ := ti q
    exact ⟨v,hv.trans (ei (mem_range_self q)).symm⟩

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
