/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphExtension

/-! # Compact extensions of arbitrary finite order on a curved face -/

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

/-- Descend the trace along the normal projection and cut it off in an
arbitrarily small collar. No derivatives are lost, even for order zero. -/
theorem trace_order_aux (i : CurvedFace) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {u : Plane → E} (c : ContDiff ℝ n u)
    (per : ∀ p q, i.toTestFace.map p = i.toTestFace.map q → u p = u q)
    {K : Set Space} (ck : IsClosed K) (off : Disjoint K (range i.toTestFace.map)) :
    ∃ A : Space → E, ContDiff ℝ n A ∧ HasCompactSupport A ∧ Disjoint K (tsupport A) ∧
      ∀ q, A (i.toTestFace.map q) = u q := by
  classical
  obtain ⟨d,pd,sep⟩ := i.tube_separated
  let Has := fun x => ∃ p : BoxPoint, |p.1| < d ∧ i.tube p = x
  let F := fun x => if h : Has x then u h.choose.2 else 0
  have ev (p : BoxPoint) (hp : |p.1| < d) : F (i.tube p) = u p.2 := by
    have h : Has (i.tube p) := ⟨p,hp,rfl⟩
    rw [show F (i.tube p) = u h.choose.2 by simp [F,h] ]
    exact per _ _ (sep _ _ h.choose_spec.1 hp h.choose.2 p.2 h.choose_spec.2).2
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
    apply (c.contDiffAt.comp x hx.contDiffAt.snd).congr_of_eventuallyEq
    filter_upwards [hm] with y hy
    exact (congrArg F hy.2.symm).trans (ev (P y) hy.1)
  obtain ⟨δ,pos,hδ⟩ := cp.exists_cthickening_subset_open (isOpen_interior.inter ck.isOpen_compl)
    (subset_inter inc (disjoint_left.mp off.symm))
  obtain ⟨χ,cχ,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := n)
    isOpen_thickening cp.isClosed (self_subset_thickening pos S)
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
    apply (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy
    simp [show χ y = 0 from hy]
  · apply disjoint_left.mpr
    intro x hx m
    have h : x ∉ tsupport χ := fun p => (hδ (sub p)).2 hx
    refine (show x ∉ tsupport (χ • F) from notMem_tsupport_iff_eventuallyEq.mpr ?_) m
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy
    simp [show χ y = 0 from hy]
  · intro q
    have h : χ (i.toTestFace.map q) = 1 := (one _).mp (mem_range_self q)
    simpa [h,tube,ray] using ev (0,q) (by simpa using pd)

/-- Extend a vector trace with compact support avoiding a prescribed closed set. -/
theorem trace_order (i : CurvedFace) {n : ℕ} {u : Plane → Space} (c : ContDiff ℝ n u)
    (per : ∀ p q, i.toTestFace.map p = i.toTestFace.map q → u p = u q)
    {K : Set Space} (ck : IsClosed K) (off : Disjoint K (range i.toTestFace.map)) :
    ∃ A : Space → Space, ContDiff ℝ n A ∧ HasCompactSupport A ∧ EqOn A 0 K ∧
      ∀ q, A (i.toTestFace.map q) = u q := by
  obtain ⟨A,ca,ka,da,e⟩ := i.trace_order_aux c per ck off
  exact ⟨A,ca,ka,fun _ hx =>
    (notMem_tsupport_iff_eventuallyEq.mp (disjoint_left.mp da hx)).self_of_nhds,e⟩

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
