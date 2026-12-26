/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFrameLift

/-! # Coefficient mass controlled by physical surface area -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.CurvedFace
open Set Fields Real MeasureTheory CoilControl CoilControl.Newton CoilControl.SmoothBoundary

theorem poly_mass (i : CurvedFace) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset FaceMode) (a : FaceMode → ℂ) (h : Label),
      (∀ q, facePoly S a q = (h q : ℂ)) →
      (2*π)^2 * (∑ k ∈ S, ‖a k‖^2) ≤ C * weightedRow i h h := by
  have cp : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  have ca : Continuous i.area := jac_cont i.toClockFace
  have pa (q) : 0 < i.area q := jac_positive i.toClockFace q
  obtain ⟨D,hD⟩ := cp.exists_bound_of_continuousOn
    (ca.inv₀ (fun q => (pa q).ne')).continuousOn
  refine ⟨|D|,abs_nonneg _,?_⟩
  intro S a h eq
  have ch : Continuous h := by
    simpa only [Function.comp_def,eq,Complex.ofReal_re] using
      Complex.continuous_re.comp (facePoly_cont S a)
  have parseval : SmoothBoundary.cell (fun q => h q ^ 2) = (2*π)^2 * (∑ k ∈ S, ‖a k‖^2) := by
    simpa only [eq,Complex.ofReal_re,Complex.ofReal_im,zero_pow (by norm_num : 2 ≠ 0),
      add_zero] using cell_face_parseval S a
  erw [← parseval,cell_eq (ch.pow 2),weightedRow,← integral_const_mul]
  apply integral_mono_ae (cell_integrable (ch.pow 2))
    (cell_integrable (continuous_const.mul ((ca.mul ch).mul ch)))
  have m : cellMeasure = (volume : Measure Plane).restrict angularCell := by
    rw [cellMeasure,Measure.restrict_congr_set Ioc_ae_eq_Icc,Measure.prod_restrict,
      Measure.volume_eq_prod ℝ ℝ]
    rfl
  rw [m]
  filter_upwards [ae_restrict_mem cp.measurableSet] with q hq
  have le : (i.area q)⁻¹ ≤ |D| :=
    (le_abs_self _).trans ((hD q hq).trans (le_abs_self _))
  have bound := (inv_le_iff_one_le_mul₀ (pa q)).mp le
  apply (le_mul_of_one_le_left (sq_nonneg (h q)) bound).trans
  simp only [Pi.mul_apply]
  exact le_of_eq (by ring)

end PlasmaLean.Circular.Construction.Flow.Persist.CurvedFace
