/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGlue

/-! # Extending a closed field from a bounded region via a collar primitive -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.CurvedFace

variable (i : CurvedFace)

open CoilControl
open scoped RealInnerProductSpace

open PhaseData



open Metric

private theorem glue_cut_regular {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K Ω : Set Space} (cp : IsCompact K) (op : IsOpen Ω) (sub : K ⊆ Ω)
    {f : Space → E} {n : WithTop ℕ∞} (le : n ≤ 2) (sm : ContDiffOn ℝ n f Ω) :
    ∃ g : Space → E, ContDiff ℝ n g ∧ HasCompactSupport g ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  obtain ⟨δ,pδ,hδ⟩ := cp.exists_cthickening_subset_open op sub
  obtain ⟨χ,smooth,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := 2)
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
    · exact ((show ContDiff ℝ 2 χ by simpa using smooth).of_le le).contDiffAt.smul
        (sm.contDiffAt (op.mem_nhds hx))
    · apply (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp
        (show x ∉ tsupport χ from fun h => hx (hδ (subχ h)))] with y hy
      simp [show χ y = 0 from hy]
  · intro x hx
    have m : x ∈ thickening (δ/2) K := self_subset_thickening (half_pos pδ) K hx
    filter_upwards [isOpen_thickening.mem_nhds m] with y hy
    simp [(one y).mp (thickening_subset_cthickening _ _ hy)]

theorem glue_potential {Ω : Set Space} {B : Space → Space} {φ : Space → ℝ}
    (out : i.Outward (core i.R i.z)) (vac : VacuumField Ω B)
    (sub : closure (core i.R i.z) ⊆ Ω) (cφ : ContDiff ℝ 2 φ)
    (pull : ∀ q, torusForm B i.R i.z q = fderiv ℝ (φ ∘ i.toTestFace.map) q) :
    ∃ (U : Set Space) (h : Space → ℝ), IsOpen U ∧ closure (core i.R i.z) ⊆ U ∧ U ⊆ Ω ∧
      ∀ x ∈ U, HasFDerivAt h (innerSL ℝ (B x)) x := by
  classical
  let C := core i.R i.z
  have oc : IsOpen C :=
    i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have surf : range i.toTestFace.map ⊆ Ω := by
    rw [i.closure_core_eq out] at sub
    exact subset_union_right.trans sub
  obtain ⟨g,dg⟩ := i.collar_potential vac surf cφ pull
  let ω := fun y => innerSL ℝ (B y)
  let A := Ω ∩ interior {y | HasFDerivAt g (ω y) y}
  have oa : IsOpen A := vac.isOpen.inter isOpen_interior
  have sa : range i.toTestFace.map ⊆ A :=
    fun x hx => ⟨surf hx,mem_interior_iff_mem_nhds.mpr (dg x hx)⟩
  have da (x) (hx : x ∈ A) : HasFDerivAt g (ω x) x := interior_subset hx.2
  have cg : ContDiffOn ℝ 2 g A := by
    apply (contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) oa).mpr
    refine ⟨fun x hx => (da x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
    have c : ContDiffOn ℝ 1 ω A :=
      (innerSL ℝ).contDiff.comp_contDiffOn
        ((vac.contDiffOn.mono inter_subset_left).of_le (by norm_num))
    exact c.congr (fun x hx => (da x hx).fderiv)
  obtain ⟨h,ch,_,eh⟩ := glue_cut_regular
    i.emb.periodicTorus.isCompact_range_torusMap oa sa le_rfl cg
  let U := Ω ∩ interior {x | C.piecewise ω (fderiv ℝ h) x = ω x}
  let W := C.piecewise ω (fderiv ℝ h)
  have ou : IsOpen U := vac.isOpen.inter isOpen_interior
  have cu : closure C ⊆ U := by
    intro x hx
    refine ⟨sub hx,mem_interior_iff_mem_nhds.mpr ?_⟩
    rw [show closure C = C ∪ range i.toTestFace.map from i.closure_core_eq out] at hx
    rcases hx with hx|hx
    · filter_upwards [oc.mem_nhds hx] with y hy
      exact piecewise_eq_of_mem _ _ _ hy
    · filter_upwards [(eh x hx).eventuallyEq_nhds,oa.mem_nhds (sa hx)] with y he hy
      by_cases m : y ∈ C
      · exact piecewise_eq_of_mem _ _ _ m
      · exact (piecewise_eq_of_notMem _ _ _ m).trans (he.fderiv_eq.trans (da y hy).fderiv)
  have loc (x : Space) : DifferentiableAt ℝ W x ∧
      ∀ u v : Space, fderiv ℝ W x u v = fderiv ℝ W x v u := by
    by_cases hx : x ∈ closure C
    · have m := cu hx
      have e : W =ᶠ[𝓝 x] ω := by
        filter_upwards [ou.mem_nhds m] with y hy
        exact interior_subset hy.2
      have db := ((vac.contDiffOn.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt
        (vac.isOpen.mem_nhds m.1)).differentiableAt one_ne_zero
      have d : HasFDerivAt ω ((innerSL ℝ).comp (fderiv ℝ B x)) x :=
        (innerSL ℝ).hasFDerivAt.comp x db.hasFDerivAt
      refine ⟨(d.congr_of_eventuallyEq e).differentiableAt,fun u v => ?_⟩
      rw [e.fderiv_eq,d.fderiv]
      exact inner_apply_symm_of_curlOp_eq_zero (vac.curl_eq_zero x m.1) u v
    · have e : W =ᶠ[𝓝 x] fderiv ℝ h := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
        exact piecewise_eq_of_notMem _ _ _ (fun m => hy (subset_closure m))
      have d := (ch.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
      refine ⟨d.congr_of_eventuallyEq e,fun u v => ?_⟩
      rw [e.fderiv_eq]
      exact (ch.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])).eq u v
  obtain ⟨f,df⟩ := convex_univ.exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen_univ
    (fun x _ => (loc x).1.differentiableWithinAt) (fun x _ => (loc x).2)
  refine ⟨U,f,ou,cu,inter_subset_left,fun x hx => ?_⟩
  have e : W x = ω x := interior_subset hx.2
  rw [show innerSL ℝ (B x) = W x from e.symm]
  exact df x trivial

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
