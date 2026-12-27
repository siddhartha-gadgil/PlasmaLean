/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphTraceOrder

/-! # Normal extensions and signed defining functions of arbitrary positive finite order -/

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
theorem normal_trace_order (i : CurvedFace) {n : ℕ} (hn : 1 ≤ n) {a b : Plane → ℝ}
    (ca : ContDiff ℝ n a) (cb : ContDiff ℝ n b)
    (pa : ∀ p q, i.toTestFace.map p = i.toTestFace.map q → a p = a q)
    (pb : ∀ p q, i.toTestFace.map p = i.toTestFace.map q → b p = b q)
    {K : Set Space} (ck : IsClosed K) (off : Disjoint K (range i.toTestFace.map)) :
    ∃ A : Space → ℝ, ContDiff ℝ n A ∧ HasCompactSupport A ∧ Disjoint K (tsupport A) ∧
      ∀ q, A (i.toTestFace.map q) = a q ∧
        ⟪gradient A (i.toTestFace.map q),i.N q⟫ = b q := by
  let u := fun p : BoxPoint => a p.2 - p.1 * b p.2
  have c : ContDiff ℝ n u :=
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
  let U := {x : Space | ContDiffAt ℝ n F x}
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
  obtain ⟨χ,cχ,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := n)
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
    · exact (show ContDiff ℝ n χ by simpa using cχ).contDiffAt.smul
        (show ContDiffAt ℝ n F x from interior_subset (hδ (sub h)).1)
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
    have cd : ContDiffAt ℝ n A (i.toTestFace.map q) := by
      have mem : i.toTestFace.map q ∈ S := mem_range_self q
      exact (show ContDiff ℝ n χ by simpa using cχ).contDiffAt.smul
        (show ContDiffAt ℝ n F _ from interior_subset (inc mem))
    have m0 : i.ray q 0 = i.toTestFace.map q := by simp [ray]
    have da : DifferentiableAt ℝ A (i.ray q 0) := m0.symm ▸ cd.differentiableAt (by exact_mod_cast (Nat.ne_of_gt hn))
    have lhs := da.hasFDerivAt.comp_hasDerivAt 0 dr
    have rhs := ((hasDerivAt_id' (0:ℝ)).mul_const (b q)).const_sub (a q)
    refine ⟨by simpa only [m0,zero_mul,sub_zero] using e.self_of_nhds,?_⟩
    rw [inner_gradient_left]
    simpa only [map_neg,m0,one_mul,neg_inj] using lhs.unique (rhs.congr_of_eventuallyEq e)

/-- A defining function near the face, with the chosen inward normal as gradient. -/
theorem signed_defining_order (i : CurvedFace) {n : ℕ} (hn : 1 ≤ n) {K : Set Space} (ck : IsClosed K)
    (off : Disjoint K (range i.toTestFace.map)) :
    ∃ d : Space → ℝ, ContDiff ℝ n d ∧ HasCompactSupport d ∧ Disjoint K (tsupport d) ∧
      ∀ q, d (i.toTestFace.map q) = 0 ∧ gradient d (i.toTestFace.map q) = i.N q := by
  obtain ⟨d,c,k,dis,e⟩ := i.normal_trace_order hn (a := fun _ => 0) (b := fun _ => 1)
    contDiff_const contDiff_const (fun _ _ _ => rfl) (fun _ _ _ => rfl) ck off
  refine ⟨d,c,k,dis,fun q => ⟨(e q).1,?_⟩⟩
  have t : d ∘ i.toTestFace.map = fun _ => 0 := funext fun p => (e p).1
  have f := fderiv_comp q (c.differentiable (by exact_mod_cast (Nat.ne_of_gt hn)) (i.toTestFace.map q))
    (show DifferentiableAt ℝ i.toTestFace.map q from (i.ak _ trivial).differentiableAt)
  rw [t,fderiv_const_apply] at f
  have sur : Function.Surjective (fderiv ℝ i.tube (0,q)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank cartEquiv.toLinearEquiv.finrank_eq).mp
      (i.tube_imm i.normal_analytic q)
  apply ext_inner_right ℝ
  intro v
  obtain ⟨w,rfl⟩ := sur v
  have tang : ⟪gradient d (i.toTestFace.map q), fderiv ℝ i.toTestFace.map q w.2⟫ = 0 := by
    rw [inner_gradient_left]
    exact (DFunLike.congr_fun f w.2).symm
  rw [i.tube_deriv i.normal_analytic,inner_add_right,inner_add_right,tang,
    real_inner_comm (fderiv ℝ i.toTestFace.map q w.2) (i.N q),i.normal,real_inner_smul_right,real_inner_smul_right,
    inner_neg_right,inner_neg_right,(e q).2,real_inner_self_eq_norm_sq,i.unit,one_pow]

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
