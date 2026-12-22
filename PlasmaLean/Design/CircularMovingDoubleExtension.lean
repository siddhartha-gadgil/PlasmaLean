/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingNeumannPressure

/-! # Compactly extending a harmonic pair on the interior -/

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

private theorem cut_regular {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

theorem double_extension
    (cp : IsCompact (closure (core i.R i.z))) {Ω : Set Space} {B : Space → Space}
    {h : Space → ℝ} (sub : closure (core i.R i.z) ⊆ Ω) (vac : VacuumField Ω B)
    (dh : ∀ x ∈ Ω, HasFDerivAt h (innerSL ℝ (B x)) x) :
    ∃ a : SmoothBoundary.HarmonicSide (core i.R i.z),
      EqOn a.Y B (closure (core i.R i.z)) ∧ ContDiff ℝ 2 (SmoothBoundary.flux i a.Y) := by
  have ch : ContDiffOn ℝ 1 h Ω := by
    apply (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) vac.isOpen).mpr
    refine ⟨fun x hx => (dh x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
    apply contDiffOn_zero.mpr
    exact ((innerSL ℝ).continuous.comp_continuousOn vac.contDiffOn.continuousOn).congr
      (fun x hx => (dh x hx).fderiv)
  obtain ⟨u,cu,ku,eu⟩ := cut_regular cp vac.isOpen sub (by norm_num) ch
  obtain ⟨Y,cy,_,ey⟩ := cut_regular cp vac.isOpen sub le_rfl vac.contDiffOn
  have dec : Tendsto u (cocompact Space) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [ku.isCompact.compl_mem_cocompact] with x hx
    exact (notMem_tsupport_iff_eventuallyEq.mp hx).self_of_nhds.symm
  have grad (x) (hx : x ∈ core i.R i.z) (v : Space) :
      fderiv ℝ u x v = inner ℝ (Y x) v := by
    have m := subset_closure hx
    rw [(eu x m).fderiv_eq,(dh x (sub m)).fderiv,(ey x m).self_of_nhds]
    rfl
  have harm (x) (hx : x ∈ core i.R i.z) : fieldDiv Y x = 0 := by
    rw [fieldDiv,(ey x (subset_closure hx)).fderiv_eq]
    exact vac.div_eq_zero _ (sub (subset_closure hx))
  refine ⟨⟨u,Y,cu,cy.of_le (by norm_num),dec,grad,harm⟩,fun x hx => (ey x hx).self_of_nhds,?_⟩
  exact i.area_smooth.mul ((cy.comp i.ak.contDiff).inner ℝ i.normal_analytic.contDiff)

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
