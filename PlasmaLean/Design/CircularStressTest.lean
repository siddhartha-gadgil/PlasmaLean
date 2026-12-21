/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCollarConstruction
public import PlasmaLean.Design.CircularFieldExtension
public import PlasmaLean.Theory.Fields.QSBallEstimate


/-! # Localization of divergence-free fields against compactly supported tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Stress

open Filter Topology Fields Vacuum Set Metric

theorem localize {F : Space → Space} {U K : Set Space} (op : IsOpen U) (ck : IsClosed K)
    (sm : ContDiffOn ℝ 1 F U) (zero : ∀ x ∈ U, fieldDiv F x = 0) {ψ : Space → ℝ}
    (test : ContDiff ℝ 1 ψ) (cp : HasCompactSupport ψ) (sub : tsupport ψ ∩ K ⊆ U) :
    ∃ G : Space → Space, ContDiff ℝ 1 G ∧ HasCompactSupport G ∧
      ∀ x ∈ K, G x = ψ x • F x ∧ fieldDiv G x = fderiv ℝ ψ x (F x) := by
  let S := tsupport ψ ∩ K
  have hk : IsCompact S := cp.isCompact.inter_right ck
  obtain ⟨δ,pδ,hδ⟩ := hk.exists_cthickening_subset_open op sub
  obtain ⟨χ,smooth,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    isOpen_thickening isClosed_cthickening
    (cthickening_subset_thickening' pδ (half_lt_self pδ) S)
  have reg : ContDiff ℝ 1 (χ • F) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact (show ContDiff ℝ 1 χ by simpa using smooth).contDiffAt.smul
        (sm.contDiffAt (op.mem_nhds hx))
    · apply (contDiffAt_const (c := (0:Space))).congr_of_eventuallyEq
      filter_upwards [isClosed_cthickening.isOpen_compl.mem_nhds
        (show x ∈ (cthickening δ S)ᶜ from fun h => hx (hδ h))] with y hy
      have hχ : χ y = 0 := by
        by_contra h
        exact hy (thickening_subset_cthickening δ S (supp ▸ (show y ∈ Function.support χ from h)))
      simp [hχ]
  refine ⟨ψ • (χ • F),test.smul reg,cp.smul_right,?_⟩
  intro x hx
  have div := QSRank.fieldDiv_smul (test.differentiable one_ne_zero x)
    (reg.differentiable one_ne_zero x)
  change _ ∧ fieldDiv (fun y => ψ y • (χ • F) y) x = _
  rw [div,QSRank.along]
  by_cases h : x ∈ tsupport ψ
  · have eq : χ • F =ᶠ[𝓝 x] F := by
      have m : x ∈ thickening (δ/2) S :=
        mem_thickening_iff.mpr ⟨x,⟨h,hx⟩,by simpa using half_pos pδ⟩
      filter_upwards [isOpen_thickening.mem_nhds m] with y hy
      simp [(one y).mp (thickening_subset_cthickening _ _ hy)]
    have e : fieldDiv (χ • F) x = 0 := by
      rw [fieldDiv,eq.fderiv_eq]
      exact zero x (sub ⟨h,hx⟩)
    rw [eq.eq_of_nhds,e,mul_zero,add_zero]
    exact ⟨congrArg (ψ x • ·) eq.eq_of_nhds,rfl⟩
  · have z : ψ x = 0 := (notMem_tsupport_iff_eventuallyEq.mp h).eq_of_nhds
    simp [z,fderiv_of_notMem_tsupport ℝ h]

end PlasmaLean.Circular.Construction.Flow.Stress
