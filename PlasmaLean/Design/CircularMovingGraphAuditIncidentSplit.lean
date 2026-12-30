/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditIncidentInterface

/-! # Splitting a vacuum germ with a single terminating sheet -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Metric Harmonic Axis Fields CoilControl PhaseData SmoothBoundary
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical Topology

open PlasmaLean.Circular.Construction.Flow.Persist
open Stress Fields.QSRank SmoothBoundary Forms Control Newtonian
open InnerProductSpace Module
open scoped Laplacian
namespace IncidentAudit
private theorem cut_three {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K Ω : Set Space} (cp : IsCompact K) (op : IsOpen Ω) (sub : K ⊆ Ω)
    {f : Space → E} {n : WithTop ℕ∞} (le : n ≤ 3) (sm : ContDiffOn ℝ n f Ω) :
    ∃ g : Space → E, ContDiff ℝ n g ∧ HasCompactSupport g ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  obtain ⟨δ,pδ,hδ⟩ := cp.exists_cthickening_subset_open op sub
  obtain ⟨χ,smooth,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := 3)
    isOpen_thickening isClosed_cthickening
    (cthickening_subset_thickening' pδ (half_lt_self pδ) K)
  have subχ : tsupport χ ⊆ cthickening δ K := by
    unfold tsupport
    rw [supp]
    exact closure_minimal (thickening_subset_cthickening _ _) isClosed_cthickening
  have comp : HasCompactSupport χ := cp.cthickening.of_isClosed_subset (isClosed_tsupport χ) subχ
  refine ⟨χ • f,contDiff_iff_contDiffAt.mpr ?_,comp.smul_right,?_⟩
  · intro x
    by_cases hx : x ∈ Ω
    · exact ((show ContDiff ℝ 3 χ by simpa using smooth).of_le le).contDiffAt.smul
        (sm.contDiffAt (op.mem_nhds hx))
    · apply (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp
        (show x ∉ tsupport χ from fun h => hx (hδ (subχ h)))] with y hy
      simp [show χ y = 0 from hy]
  · intro x hx
    have m : x ∈ thickening (δ/2) K := self_subset_thickening (half_pos pδ) K hx
    filter_upwards [isOpen_thickening.mem_nhds m] with y hy
    simp [(one y).mp (thickening_subset_cthickening _ _ hy)]

theorem extension {K D : Set Space} (cp : IsCompact K) {B : Space → Space}
    (v : VacuumField D B) (sub : K ⊆ D) :
    ∃ (V : Set Space) (C : Space → Space), K ⊆ V ∧ V ⊆ D ∧ ContDiff ℝ 3 C ∧
      VacuumField V C ∧ EqOn C B V := by
  obtain ⟨C,c,_,h⟩ := cut_three cp v.isOpen sub (le_refl (3:WithTop ℕ∞))
    (v.analyticOnNhd.contDiffOn v.isOpen.uniqueDiffOn)
  let V := D ∩ interior {x | C x = B x}
  have e : EqOn C B V := fun _ m => interior_subset m.2
  exact ⟨V,C,fun x hx => ⟨sub hx,mem_interior_iff_mem_nhds.mpr (h x hx)⟩,inter_subset_left,
    c,vacuum_congr (v.mono (v.isOpen.inter isOpen_interior) inter_subset_left) e,e⟩

/-- Split an arbitrary two-sided tangent vacuum germ into two vacuum fields
on overlapping open neighbourhoods of the closed sides. -/
theorem split (i : CurvedFace) (out : i.Outward (core i.R i.z))
    (cp : IsCompact (closure (core i.R i.z)))
    {D : Set Space} {B : Space → Space} (v : VacuumField D B)
    (sub : range i.toTestFace.map ⊆ D) (tan : TangentTrace i.R i.z B) :
    ∃ (V : Set Space) (I F : Space → Space), range i.toTestFace.map ⊆ V ∧
      V ⊆ D ∧ IsOpen V ∧ VacuumField (core i.R i.z ∪ V) I ∧
      VacuumField (V ∪ (closure (core i.R i.z))ᶜ) F ∧ EqOn F (B-I) V ∧
      ∃ R C : ℝ, ∀ x, R < ‖x‖ → ‖F x‖ ≤ C * ‖x‖ ^ (-3 : ℝ) := by
  let A := core i.R i.z
  have oa : IsOpen A :=
    i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  obtain ⟨V,Y,m,inc,c,u,eq⟩ := extension i.emb.periodicTorus.isCompact_range_torusMap v sub
  have ty : TangentTrace i.R i.z Y := fun q => by
    obtain ⟨w,e⟩ := tan q
    exact ⟨w,e.trans (eq (m (mem_range_self q))).symm⟩
  let G := i.terminatingField Y
  obtain ⟨vg,R,C,_,_,d⟩ := i.terminating_vacuum u m
  let W := response A Y
  let E := (closure A)ᶜ
  have oe : IsOpen E := isClosed_closure.isOpen_compl
  have ag : A ⊆ (range i.toTestFace.map)ᶜ := pathComponentIn_subset
  have eg : E ⊆ (range i.toTestFace.map)ᶜ := compl_subset_compl.mpr (by
    unfold A; rw [i.closure_core_eq out]; exact subset_union_right)
  have wi : EqOn W (Y-G) (V ∩ A) := by
    intro y hy
    change response A Y y = _
    rw [across i out cp c u ty hy.1 (ag hy.2),indicator_of_mem hy.2]
    rfl
  have we : EqOn W (-G) (V ∩ E) := by
    intro y hy
    change response A Y y = _
    rw [across i out cp c u ty hy.1 (eg hy.2),indicator_of_notMem
      (show y ∉ A from fun b => hy.2 (subset_closure b)),zero_sub]
    rfl
  have ve : VacuumField E (-G) := by simpa using (vg.mono oe eg).smul (-1)
  have vw : VacuumField V W := by
    apply vacuum_through (A := A) u.isOpen (response_smooth c u cp)
    · exact vacuum_congr ((u.mono (u.isOpen.inter oa) inter_subset_left).sub
        (vg.mono (u.isOpen.inter oa) (inter_subset_right.trans ag))) wi
    · exact vacuum_congr (ve.mono (u.isOpen.inter oe) inter_subset_right) we
  have geo : EqOn G (Y-W) (A ∩ V) := by
    intro x hx
    rw [Pi.sub_apply,wi ⟨hx.2,hx.1⟩,Pi.sub_apply]
    abel
  obtain ⟨I,vi,_,mi⟩ := CurvedFace.paste_vacuum (vg.mono oa ag) (u.sub vw) geo
  obtain ⟨F,vf,mf,ef⟩ := CurvedFace.paste_vacuum vw ve we
  obtain ⟨M,bnd⟩ := cp.isBounded.exists_norm_le
  refine ⟨V,I,F,m,inc,u.isOpen,vi,vf,?_,max M R,C,?_⟩
  · intro x hx
    rw [Pi.sub_apply,mf hx,mi hx,Pi.sub_apply,eq hx]
    abel
  · intro x hx
    obtain ⟨mx,rx⟩ := max_lt_iff.mp hx
    rw [ef (show x ∈ E from fun h => mx.not_ge (bnd x h)),Pi.neg_apply,norm_neg]
    exact d x rx
end IncidentAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
