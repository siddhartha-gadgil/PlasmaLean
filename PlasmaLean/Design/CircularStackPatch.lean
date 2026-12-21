/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStackDirection

/-! # Patching a vanishing two-jet by zero -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Fields Filter Topology

private theorem patch_deriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω U : Set Space} {f : Space → F} (op : IsOpen U) (df : DifferentiableOn ℝ f U)
    (v : ∀ x ∈ U ∩ frontier Ω, f x = 0 ∧ fderiv ℝ f x = 0) :
    DifferentiableOn ℝ (Ω.indicator f) U ∧
    ∀ x ∈ U, fderiv ℝ (Ω.indicator f) x = Ω.indicator (fderiv ℝ f) x := by
  have d (x) (hx : x ∈ U) : HasFDerivAt (Ω.indicator f) (Ω.indicator (fderiv ℝ f) x) x := by
    have h := (df.differentiableAt (op.mem_nhds hx)).hasFDerivAt
    have h0 := hasFDerivAt_const (𝕜 := ℝ) (0 : F) x
    by_cases hi : x ∈ interior Ω
    · rw [indicator_of_mem (interior_subset hi)]
      exact h.congr_of_eventuallyEq (isOpen_interior.eventually_mem hi |>.mono
        fun _ hm => indicator_of_mem (interior_subset hm) _)
    by_cases hc : x ∈ closure Ω
    · obtain ⟨vf,vd⟩ := v x ⟨hx,hc,hi⟩
      have a : Ω.indicator f x = 0 := by by_cases h : x ∈ Ω <;> simp [h,vf]
      have b : Ω.indicator (fderiv ℝ f) x = 0 := by by_cases h : x ∈ Ω <;> simp [h,vd]
      rw [vd] at h
      rw [b,← hasFDerivWithinAt_univ,← union_compl_self Ω]
      exact (h.hasFDerivWithinAt.congr (fun _ hm => indicator_of_mem hm _) (a.trans vf.symm)).union
        (h0.hasFDerivWithinAt.congr (fun _ hm => indicator_of_notMem hm _) a)
    · rw [indicator_of_notMem (fun hm => hc (subset_closure hm))]
      exact h0.congr_of_eventuallyEq (isClosed_closure.isOpen_compl.eventually_mem hc |>.mono
        fun _ hn => indicator_of_notMem (fun hm => hn (subset_closure hm)) _)
  exact ⟨fun x hx => (d x hx).differentiableAt.differentiableWithinAt,fun x hx => (d x hx).fderiv⟩

theorem patch_smooth {Ω U : Set Space} {B : Space → Space} (op : IsOpen U)
    (sm : ContDiffOn ℝ 2 B U) (van : ∀ x ∈ U ∩ frontier Ω,
      B x = 0 ∧ fderiv ℝ B x = 0 ∧ fderiv ℝ (fderiv ℝ B) x = 0) :
    ContDiffOn ℝ 2 (Ω.indicator B) U ∧
    ∀ x ∈ U, fderiv ℝ (Ω.indicator B) x = Ω.indicator (fderiv ℝ B) x := by
  classical
  obtain ⟨db,_,ds⟩ := (contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) op).mp sm
  obtain ⟨dd,_,cs⟩ := (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) op).mp ds
  obtain ⟨d₀,e₀⟩ := patch_deriv (Ω := Ω) op db
    (fun x hx => ⟨(van x hx).1,(van x hx).2.1⟩)
  obtain ⟨d₁,e₁⟩ := patch_deriv (Ω := Ω) op dd (fun x hx => (van x hx).2)
  refine ⟨(contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) op).mpr ⟨d₀,by simp,?_⟩,e₀⟩
  refine ContDiffOn.congr ?_ e₀
  refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) op).mpr ⟨d₁,by simp,?_⟩
  refine ContDiffOn.congr ?_ e₁
  rw [contDiffOn_zero]
  exact ContinuousOn.piecewise (t := Ω) (fun x hx => (van x hx).2.2)
    (cs.continuousOn.mono inter_subset_left) continuousOn_const

end PlasmaLean.Circular.CoilControl
