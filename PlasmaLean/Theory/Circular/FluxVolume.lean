/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Flux of compact sets on a transverse section -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular
open MeasureTheory Set

/-- A nonempty compact set cannot lie strictly inside a compact region of
equal flux when the density on the larger region is continuous and positive. -/
theorem flux_not_inside {K L : Set (ℝ × ℝ)} {d : ℝ × ℝ → ℝ}
    (ck : IsCompact K) (cl : IsCompact L) (nk : K.Nonempty)
    (cd : ContinuousOn d L) (dp : ∀ z ∈ L, 0 < d z)
    (eq : (∫ z in K, d z) = ∫ z in L, d z) : ¬ K ⊆ interior L := by
  intro sub
  have hi : IntegrableOn d L := cd.integrableOn_compact cl
  have hz : (∫ z in L \ K, d z) = 0 := by
    rw [setIntegral_sdiff ck.measurableSet hi (sub.trans interior_subset),eq,sub_self]
  have hn : 0 ≤ᵐ[volume.restrict (L \ K)] d :=
    ae_restrict_of_forall_mem (cl.measurableSet.diff ck.measurableSet)
      (fun z h => (dp z h.1).le)
  have he := (integral_eq_zero_iff_of_nonneg_ae hn (hi.mono_set sdiff_subset)).mp hz
  have ho : IsOpen (interior L \ K) := isOpen_interior.sdiff ck.isClosed
  have hd : EqOn d 0 (interior L \ K) :=
    Measure.eqOn_open_of_ae_eq
      (ae_restrict_of_ae_restrict_of_subset (sdiff_subset_sdiff_left interior_subset) he)
      ho (cd.mono (sdiff_subset.trans interior_subset)) continuousOn_const
  have back : interior L ⊆ K := by
    intro z h
    by_contra hk
    exact (dp z (interior_subset h)).ne' (hd ⟨h,hk⟩)
  have op : IsOpen K := (sub.antisymm back).symm ▸ isOpen_interior
  exact ck.ne_univ ((show IsClopen K from ⟨ck.isClosed,op⟩).eq_univ nk)

/-- An injective section map preserving the weighted Jacobian preserves the
flux of each compact subset on which the density is positive before and after. -/
theorem flux_volume {K : Set (ℝ × ℝ)} {d : ℝ × ℝ → ℝ} {R : ℝ × ℝ → ℝ × ℝ}
    (ck : IsCompact K) (inj : InjOn R K) (dp : ∀ z ∈ K ∪ R '' K, 0 < d z)
    (jac : ∀ z ∈ K, DifferentiableAt ℝ R z ∧ d (R z) * (fderiv ℝ R z).det = d z) :
    (∫ z in K, d z) = ∫ z in R '' K, d z := by
  let : Measure.IsAddHaarMeasure volume (G := ℝ × ℝ) := Measure.prod.instIsAddHaarMeasure _ _
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume ck.measurableSet
    (f' := fderiv ℝ R) (fun z hz => (jac z hz).1.hasFDerivAt.hasFDerivWithinAt) inj]
  apply setIntegral_congr_fun ck.measurableSet
  intro z hz
  have hj := (jac z hz).2
  have hdet : 0 < (fderiv ℝ R z).det :=
    pos_of_mul_pos_right (hj.symm ▸ dp z (Or.inl hz)) (dp _ (Or.inr ⟨z,hz,rfl⟩)).le
  simp only [smul_eq_mul,abs_of_pos hdet]
  rw [mul_comm,hj]

end PlasmaLean.Circular
