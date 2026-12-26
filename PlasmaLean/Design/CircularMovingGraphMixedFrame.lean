/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphMixedSobolev

/-! # Smooth frame inversion at all Sobolev orders -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Filter Topology
open Set Fields MeasureTheory
open scoped ShapeCoefficient RealInnerProductSpace

open Vacuum Fields.QSRank
namespace AmbientShift

open scoped ContDiff




open Metric

private theorem spatial_cut {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K Ω : Set Space} (cp : IsCompact K) (op : IsOpen Ω) (sub : K ⊆ Ω)
    {f : Space → E} (sm : ContDiffOn ℝ ∞ f Ω) :
    ∃ g : Space → E, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  obtain ⟨δ,pδ,hδ⟩ := cp.exists_cthickening_subset_open op sub
  obtain ⟨χ,smooth,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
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
    · exact (show ContDiff ℝ ∞ χ by simpa using smooth).contDiffAt.smul
        (sm.contDiffAt (op.mem_nhds hx))
    · apply (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp
        (show x ∉ tsupport χ from fun h => hx (hδ (subχ h)))] with y hy
      simp [show χ y = 0 from hy]
  · intro x hx
    have m : x ∈ thickening (δ/2) K := self_subset_thickening (half_pos pδ) K hx
    filter_upwards [isOpen_thickening.mem_nhds m] with y hy
    simp [(one y).mp (thickening_subset_cthickening _ _ hy)]



variable {U K : Set Space} {v : gradientSpace U} {n : ℕ}

/-- Smooth change of frame on a compact boundary neighborhood, preserving every
represented order of weak differentiation. -/
theorem vectorH_frame (mu : MeasurableSet U) (cp : IsCompact K)
    {X Y Z : Space → Space} (cx : ContDiff ℝ ∞ X) (cy : ContDiff ℝ ∞ Y)
    (cz : ContDiff ℝ ∞ Z) (nz : ∀ x ∈ K, ⟪cross (X x) (Y x),Z x⟫ ≠ 0)
    (dx : WindowH (U ∩ K) n (fun x => ⟪X x,v.val x⟫))
    (dy : WindowH (U ∩ K) n (fun x => ⟪Y x,v.val x⟫))
    (dz : WindowH (U ∩ K) n (fun x => ⟪Z x,v.val x⟫)) :
    VectorH (U ∩ K) n v := by
  intro e
  let d := fun x => ⟪cross (X x) (Y x),Z x⟫
  have cd : ContDiff ℝ ∞ d :=
    ((crossBilinear.contDiff.comp cx).clm_apply cy).inner ℝ cz
  let V := {x | d x ≠ 0}
  have op : IsOpen V := isOpen_ne_fun cd.continuous continuous_const
  have sub : K ⊆ V := fun x hx => nz x hx
  have ci : ContDiffOn ℝ ∞ (fun x => (d x)⁻¹) V :=
    cd.contDiffOn.inv (fun _ hx => hx)
  obtain ⟨b,cb,_,eq⟩ := spatial_cut cp op sub ci
  let a := fun x => b x * ⟪cross (Y x) (Z x),e⟫
  let r := fun x => b x * ⟪cross (Z x) (X x),e⟫
  let s := fun x => b x * ⟪cross (X x) (Y x),e⟫
  have ca : ContDiff ℝ ∞ a := cb.mul
    (((crossBilinear.contDiff.comp cy).clm_apply cz).inner ℝ contDiff_const)
  have cr : ContDiff ℝ ∞ r := cb.mul
    (((crossBilinear.contDiff.comp cz).clm_apply cx).inner ℝ contDiff_const)
  have cs : ContDiff ℝ ∞ s := cb.mul
    (((crossBilinear.contDiff.comp cx).clm_apply cy).inner ℝ contDiff_const)
  have d2 := ((dx.mul ca).add (dy.mul cr)).add (dz.mul cs)
  have m := mu.inter cp.measurableSet
  apply d2.restrict_eq m m (Subset.refl _)
  intro x hx
  have h := congrArg (fun z => ⟪z,v.val x⟫) (frame_decompose (X x) (Y x) (Z x) e)
  simp only [inner_add_left,real_inner_smul_left] at h
  simp only [Pi.add_apply,Pi.mul_apply,a,r,s,(eq x hx.2).self_of_nhds,mul_assoc,
    ← mul_add,← h]
  exact (inv_mul_cancel_left₀ (nz x hx.2) _).symm


theorem WindowH.of_derivatives {f : Space → ℝ} (m : WindowL2 U f)
    (h : ∀ T, ∃ u, WindowH U n u ∧ WeakD U f u T) : WindowH U (n+1) f := by
  induction n with
  | zero => exact ⟨m,h⟩
  | succ n ih =>
    refine ⟨ih ?_,h⟩
    intro T
    obtain ⟨u,hu,e⟩ := h T
    exact ⟨u,hu.1,e⟩

theorem vectorH_zero (v : gradientSpace U) (K : Set Space) : VectorH (U ∩ K) 0 v :=
  fun _ => WindowL2.restrict (fun _ cp => row_mem cp continuous_const v) inter_subset_left

end AmbientShift
end PlasmaLean.Circular.Construction.Flow.Persist
