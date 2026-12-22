/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallOuterShellEndpoints

/-! # Cutoffs and flux tests on the exterior side of a torus -/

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

theorem CurvedFace.outward_cutoff (i : CurvedFace) (out : i.Outward (core i.R i.z))
    {K : Set Space} (ck : IsClosed K) (off : Disjoint K (range i.toTestFace.map))
    {d : ℝ} (pd : 0 < d) :
    ∃ (h : ℝ) (χ : Space → ℝ) (M : ℝ), 0 < h ∧ h < d ∧ 0 < M ∧ ContDiff ℝ 2 χ ∧
      (∀ x, |χ x| ≤ M ∧ ‖fderiv ℝ χ x‖ ≤ M) ∧
      (∀ x ∈ range i.toTestFace.map, χ =ᶠ[𝓝 x] fun _ => 1) ∧ Disjoint K (tsupport χ) ∧
      ((core i.R i.z)ᶜ ∩ tsupport χ ⊆ i.tube '' cutBox h) := by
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
    have le : 0 ≤ r := by
      by_contra! neg
      have inside := (side (-r) ⟨neg_pos.mpr neg,(neg_lt.mp hr.1).trans_le (min_le_right _ _)⟩ q).1
      rw [neg_neg] at inside
      exact hx inside
    obtain ⟨p,hp,e⟩ := i.tube_cell r q
    exact ⟨(r,p),⟨⟨le,hr.2.le⟩,hp⟩,e⟩

namespace CurvedFace

theorem outward_cost (i : CurvedFace) (out : i.Outward (core i.R i.z))
    {K : Set Space} (ck : IsClosed K) (off : Disjoint K (range i.toTestFace.map)) :
    ∃ h C : ℝ, 0 < h ∧ 0 < C ∧
    ∀ D ⊆ (core i.R i.z)ᶜ, MeasurableSet D →
    ∀ F : ℝ → Plane → ℂ, ContDiff ℝ 2 (Function.uncurry F) →
    (∀ r, FacePeriodic (F r)) → ∀ L : ℂ →L[ℝ] ℝ, ‖L‖ ≤ 1 →
    ∃ A : Space → Space, ClosedTest univ A ∧ (∀ x ∈ K, A x = 0) ∧
      (∀ q w, inner ℝ (fderiv ℝ i.toTestFace.map q w) (A (i.toTestFace.map q)) =
        L (fderiv ℝ (F 0) q w)) ∧
      (∫ x in D, ‖A x‖^2) ≤ C * ∫ r in (0:ℝ)..h, cylinderFirst F r := by
  obtain ⟨a,J,pa,pj,probe⟩ := i.compact_probe
  obtain ⟨b,B,pb,pp,bulk⟩ := i.tube_bulk
  obtain ⟨h,χ,M,ph,hd,pm,cc,bd,one,dis,inc⟩ := i.outward_cutoff out ck off (lt_min pa pb)
  let T := 2*M^2*(J^2+1)
  have pt : 0 < T := by unfold T; positivity
  refine ⟨h,B*(T*(4*(2*π)^2)),ph,by positivity,?_⟩
  intro D sub md F cf per L le
  obtain ⟨A,c,t,z,eq,bound⟩ := probe χ M pm cc bd one F cf per L le
  refine ⟨A,t,fun x hx => z x (disjoint_left.mp dis hx),eq,?_⟩
  have cut : D ∩ tsupport χ ⊆ i.tube '' cutBox h := by
    exact (inter_subset_inter sub Subset.rfl).trans inc
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero md
    (show D ∩ tsupport χ ⊆ D from inter_subset_left) (fun x hx => by
      simp [z x (fun e => hx.2 ⟨hx.1,e⟩)])]
  apply (bulk h ph (lt_min_iff.mp hd).2 _ cut (fun x => ‖A x‖^2)
    (c.norm.pow 2) (fun _ => sq_nonneg _)).trans
  rw [mul_assoc B,mul_assoc T]
  apply mul_le_mul_of_nonneg_left _ pp.le
  have c1 : ContDiff ℝ 1 (Function.uncurry F) := cf.of_le (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_left (cylinder_total c1 ph) pt.le)
  rw [← integral_const_mul]
  have cp := compact_cutBox h
  have ca := c.comp (i.tube_analytic i.normal_analytic).continuous
  have cg := ((c1.continuous_fderiv one_ne_zero).norm.pow 2).add (cf.continuous.norm.pow 2)
  apply setIntegral_mono_on (ca.norm.pow 2 |>.continuousOn.integrableOn_compact cp)
    ((continuous_const.mul cg).continuousOn.integrableOn_compact cp) cp.measurableSet
  intro p hp
  exact bound p (by rw [abs_of_nonneg hp.1.1]; exact hp.1.2.trans_lt (lt_min_iff.mp hd).1) hp.2

end CurvedFace

end PlasmaLean.Circular.Construction.Flow.Persist
