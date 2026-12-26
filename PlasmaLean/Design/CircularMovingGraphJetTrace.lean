/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphTraceOrder

/-! # Compact extensions preserving a prescribed normal jet -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.CurvedFace

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open Metric
open scoped ContDiff


open scoped RealInnerProductSpace

/-- Realize prescribed height and normal derivative by extension in a thin collar. -/
theorem normal_trace (i : CurvedFace) {a b : Plane → ℝ}
    (ca : ContDiff ℝ 8 a) (cb : ContDiff ℝ 8 b)
    (pa : ∀ p q, i.toTestFace.map p = i.toTestFace.map q → a p = a q)
    (pb : ∀ p q, i.toTestFace.map p = i.toTestFace.map q → b p = b q)
    {K : Set Space} (ck : IsClosed K) (off : Disjoint K (range i.toTestFace.map)) :
    ∃ A : Space → ℝ, ContDiff ℝ 8 A ∧ HasCompactSupport A ∧ Disjoint K (tsupport A) ∧
      ∀ q, A (i.toTestFace.map q) = a q ∧
        ⟪gradient A (i.toTestFace.map q),i.N q⟫ = b q := by
  let u := fun p : BoxPoint => a p.2 - p.1 * b p.2
  have c : ContDiff ℝ 8 u :=
    (ca.comp contDiff_snd).sub (contDiff_fst.mul (cb.comp contDiff_snd))
  classical
  obtain ⟨d,pd,sep⟩ := i.tube_separated
  let Has := fun x => ∃ p : BoxPoint, |p.1| < d ∧ i.tube p = x
  let F : Space → ℝ := fun x => if h : Has x then u h.choose else 0
  have ev (p : BoxPoint) (hp : |p.1| < d) : F (i.tube p) = u p := by
    have h : Has (i.tube p) := ⟨p,hp,rfl⟩
    rw [show F (i.tube p) = u h.choose by simp [F,h] ]
    obtain ⟨hr,eq⟩ := sep _ _ h.choose_spec.1 hp h.choose.2 p.2 h.choose_spec.2
    simp only [u,hr,pa _ _ eq,pb _ _ eq]
  let S := range i.toTestFace.map
  have cp : IsCompact S := i.emb.periodicTorus.isCompact_range_torusMap
  let U := {x : Space | ContDiffAt ℝ 8 F x}
  have inc : S ⊆ interior U := by
    rintro _ ⟨q,rfl⟩
    obtain ⟨P,an,left,right,_⟩ := i.tube_inverse q
    have base : P (i.toTestFace.map q) = (0,q) := by
      simpa [tube,ray] using left.self_of_nhds
    have small : ∀ᶠ y in 𝓝 (i.toTestFace.map q), |(P y).1| < d :=
      an.continuousAt.fst.abs.eventually (gt_mem_nhds (by simpa [base] using pd))
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [an.eventually_analyticAt,(small.and right).eventually_nhds] with x hx hm
    apply (c.contDiffAt.comp x hx.contDiffAt).congr_of_eventuallyEq
    filter_upwards [hm] with y hy
    exact (congrArg F hy.2.symm).trans (ev (P y) hy.1)
  obtain ⟨δ,pos,hδ⟩ := cp.exists_cthickening_subset_open (isOpen_interior.inter ck.isOpen_compl)
    (subset_inter inc (disjoint_left.mp off.symm))
  obtain ⟨χ,cχ,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := 8)
    isOpen_thickening isClosed_cthickening
    (cthickening_subset_thickening' pos (half_lt_self pos) S)
  have sub : tsupport χ ⊆ cthickening δ S := by
    unfold tsupport
    rw [supp]
    exact closure_minimal (thickening_subset_cthickening _ _) isClosed_cthickening
  have k : HasCompactSupport χ := cp.cthickening.of_isClosed_subset (isClosed_tsupport _) sub
  refine ⟨χ • F,contDiff_iff_contDiffAt.mpr ?_,k.smul_right,?_,?_⟩
  · intro x
    by_cases h : x ∈ tsupport χ
    · exact (show ContDiff ℝ 8 χ by simpa using cχ).contDiffAt.smul
        (show ContDiffAt ℝ 8 F x from interior_subset (hδ (sub h)).1)
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy
    simp [show χ y = 0 from hy]
  · apply disjoint_left.mpr
    intro x hx m
    have h : x ∉ tsupport χ := fun p => (hδ (sub p)).2 hx
    refine (show x ∉ tsupport (χ • F) from notMem_tsupport_iff_eventuallyEq.mpr ?_) m
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy
    simp [show χ y = 0 from hy]
  · intro q
    let A := χ • F
    have m : i.toTestFace.map q ∈ thickening (δ/2) S :=
      self_subset_thickening (half_pos pos) _ (mem_range_self q)
    have h : ∀ᶠ y in 𝓝 (i.toTestFace.map q), χ y = 1 := by
      filter_upwards [isOpen_thickening.mem_nhds m] with y hy
      exact (one y).mp (thickening_subset_cthickening _ _ hy)
    have dr : HasDerivAt (i.ray q) (-i.N q) 0 := by
      simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const (-i.N q)).const_add
        (i.toTestFace.map q)
    have e : (fun r => A (i.ray q r)) =ᶠ[𝓝 0] (fun r => a q - r * b q) := by
      have l : Tendsto (i.ray q) (𝓝 0) (𝓝 (i.toTestFace.map q)) := by
        simpa [ray] using dr.continuousAt.tendsto
      filter_upwards [l.eventually h,continuousAt_id.abs.eventually
        (gt_mem_nhds (show |(0:ℝ)| < d by simpa using pd))] with r hr small
      change χ (i.ray q r) • F (i.tube (r,q)) = _
      rw [hr,one_smul,ev _ small]
    have cd : ContDiffAt ℝ 8 A (i.toTestFace.map q) := by
      have mem : i.toTestFace.map q ∈ S := mem_range_self q
      exact (show ContDiff ℝ 8 χ by simpa using cχ).contDiffAt.smul
        (show ContDiffAt ℝ 8 F _ from interior_subset (inc mem))
    have m0 : i.ray q 0 = i.toTestFace.map q := by simp [ray]
    have da : DifferentiableAt ℝ A (i.ray q 0) := m0.symm ▸ cd.differentiableAt (by norm_num)
    have lhs := da.hasFDerivAt.comp_hasDerivAt 0 dr
    have rhs := ((hasDerivAt_id' (0:ℝ)).mul_const (b q)).const_sub (a q)
    refine ⟨by simpa only [m0,zero_mul,sub_zero] using e.self_of_nhds,?_⟩
    rw [inner_gradient_left]
    simpa only [map_neg,m0,one_mul,neg_inj] using lhs.unique (rhs.congr_of_eventuallyEq e)

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
