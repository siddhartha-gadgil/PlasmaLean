/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCartesianField

/-! # A uniform integral bound at the singularity of the Biot–Savart kernel -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set MeasureTheory Metric Fields

open Real

theorem inverse_square : ∀ x : Space,
    IntegrableOn (fun y => (‖x-y‖^2)⁻¹) (ball x 1) ∧
    (∫ y in ball x 1, (‖x-y‖^2)⁻¹) = 4*π := by
  let f := fun y : Space => (‖y‖^2)⁻¹
  have hi : IntegrableOn f (ball 0 1) := by
    apply (integrableOn_fun_norm_addHaar (volume : Measure Space)
      (f := fun r => (r^2)⁻¹)).mpr
    refine (integrableOn_const (C := (1 : ℝ)) (by simp [Real.volume_Ioo])).congr_fun ?_ measurableSet_Ioo
    intro r hr
    simp [smul_eq_mul,hr.1.ne']
  have mass : (∫ y in ball 0 1, f y) = 4*π := by
    let g := (Iio (1 : ℝ)).indicator (fun r => (r^2)⁻¹)
    have eq : (ball (0 : Space) 1).indicator f = fun x => g ‖x‖ := by
      ext x
      simp [indicator,g,f,mem_ball]
    have rad : (∫ t in Ioi (0 : ℝ), t^2 * g t) = 1 := by
      have z : (fun t => t^2 * g t) = (Iio (1 : ℝ)).indicator (fun t => t^2 * (t^2)⁻¹) := by
        ext t
        by_cases ht : t ∈ Iio (1 : ℝ) <;> simp [g,ht]
      rw [z,setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio]
      refine (setIntegral_congr_fun measurableSet_Ioo (g := fun _ => (1 : ℝ)) ?_).trans ?_
      · intro t ht
        simp [ht.1.ne']
      · simp
    rw [← integral_indicator measurableSet_ball,eq,integral_fun_norm_addHaar volume g]
    simp [measureReal_def, ENNReal.toReal_ofReal (show 0 ≤ π*4/3 by positivity),
      smul_eq_mul,rad]
    ring
  intro x
  have mp : MeasurePreserving (MeasurableEquiv.subLeft x) volume volume :=
    Measure.measurePreserving_sub_left volume x
  have he := (MeasurableEquiv.subLeft x).measurableEmbedding
  have eq : (MeasurableEquiv.subLeft x) ⁻¹' ball 0 1 = ball x 1 := by
    ext y
    change x - y ∈ ball (0 : Space) 1 ↔ y ∈ ball x 1
    rw [mem_ball,dist_zero_right,mem_ball,dist_comm,dist_eq_norm]
  rw [← eq]
  exact ⟨(mp.integrableOn_comp_preimage he).mpr hi,(mp.setIntegral_preimage_emb he f _).trans mass⟩

end PlasmaLean.Circular.CoilControl
