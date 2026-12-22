/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallDirectionShellEndpoints

/-! # A smooth cutoff supported on a thin inward collar in the plasma -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


open PhaseData Metric Filter Topology

theorem CurvedFace.inward_cutoff (i : CurvedFace) (out : i.Outward (core i.R i.z))
    {K : Set Space} (ck : IsClosed K) (off : Disjoint K (range i.toTestFace.map))
    {d : ℝ} (pd : 0 < d) :
    ∃ (h : ℝ) (χ : Space → ℝ) (M : ℝ), 0 < h ∧ h < d ∧ 0 < M ∧ ContDiff ℝ 2 χ ∧
      (∀ x, |χ x| ≤ M ∧ ‖fderiv ℝ χ x‖ ≤ M) ∧
      (∀ x ∈ range i.toTestFace.map, χ =ᶠ[𝓝 x] fun _ => 1) ∧ Disjoint K (tsupport χ) ∧
      (core i.R i.z ∩ tsupport χ ⊆
        (fun p : BoxPoint => i.tube (-p.1,p.2)) '' cutBox h) := by
  obtain ⟨a,pa,side⟩ := out
  let h := min (d/2) a
  have ph : 0 < h := lt_min (half_pos pd) pa
  let S := range i.toTestFace.map
  let U := Kᶜ ∩ interior (i.tube '' (Ioo (-h) h ×ˢ univ))
  have op : IsOpen U := ck.isOpen_compl.inter isOpen_interior
  have small : S ⊆ U := by
    rintro _ ⟨q,rfl⟩
    exact ⟨disjoint_left.mp off.symm (mem_range_self q),
      mem_interior_iff_mem_nhds.mpr (i.tube_neighbourhood ph q)⟩
  have cp : IsCompact S := i.emb.periodicTorus.isCompact_range_torusMap
  obtain ⟨δ,pδ,inc⟩ := cp.exists_cthickening_subset_open op small
  obtain ⟨χ,smooth,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := 2)
    isOpen_thickening isClosed_cthickening
    (cthickening_subset_thickening' pδ (half_lt_self pδ) S)
  have c : ContDiff ℝ 2 χ := by simpa using smooth
  have sub : tsupport χ ⊆ cthickening δ S := by
    unfold tsupport
    rw [supp]
    exact closure_minimal (thickening_subset_cthickening _ _) isClosed_cthickening
  have compact : HasCompactSupport χ :=
    (cp.cthickening (r := δ)).of_isClosed_subset (isClosed_tsupport χ) sub
  obtain ⟨A,ha⟩ := compact.exists_bound_of_continuous c.continuous
  obtain ⟨B,hb⟩ := compact.isCompact.exists_bound_of_continuousOn
    (c.continuous_fderiv (by norm_num)).continuousOn
  refine ⟨h,χ,max 1 (max A B),ph,(min_le_left _ _).trans_lt (half_lt_self pd),
    lt_of_lt_of_le one_pos (le_max_left _ _),c,?_,?_,?_,?_⟩
  · intro x
    constructor
    · rw [← Real.norm_eq_abs]
      exact (ha x).trans ((le_max_left _ _).trans (le_max_right _ _))
    by_cases hx : x ∈ tsupport χ
    · exact (hb x hx).trans ((le_max_right _ _).trans (le_max_right _ _))
    rw [fderiv_of_notMem_tsupport ℝ hx,norm_zero]
    exact zero_le_one.trans (le_max_left _ _)
  · intro x hx
    have mem : x ∈ thickening (δ/2) S :=
      mem_thickening_iff.mpr ⟨x,hx,by simpa using half_pos pδ⟩
    filter_upwards [isOpen_thickening.mem_nhds mem] with y hy
    exact (one y).mp (thickening_subset_cthickening _ _ hy)
  · exact disjoint_left.mpr fun _ hx hy => (inc (sub hy)).1 hx
  · rintro x ⟨hx,hy⟩
    obtain ⟨⟨r,q⟩,⟨hr,_⟩,rfl⟩ := interior_subset (inc (sub hy)).2
    change r ∈ Ioo (-h) h at hr
    have le : r ≤ 0 := le_of_not_gt fun pr =>
      (side r ⟨pr,hr.2.trans_le (min_le_right _ _)⟩ q).2 (subset_closure hx)
    obtain ⟨p,hp,e⟩ := i.tube_cell r q
    exact ⟨(-r,p),⟨⟨neg_nonneg.mpr le,(neg_lt.mp hr.1).le⟩,hp⟩,by simpa using e⟩

end PlasmaLean.Circular.Construction.Flow.Persist
