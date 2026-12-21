/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPressureAE

/-! # Integrating a lifted differential over one angular cell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology


def angleCell : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc (-π) π)).prod (volume.restrict (Ioc (-π) π))

instance : IsFiniteMeasure angleCell := by
  unfold angleCell
  infer_instance

theorem cell_ac : angleCell ≪ (volume.prod volume) := by
  rw [angleCell,Measure.prod_restrict]
  exact Measure.restrict_le_self.absolutelyContinuous

theorem continuous_cell {f : ℝ × ℝ → ℝ} (c : Continuous f) : Integrable f angleCell := by
  rw [angleCell,Measure.prod_restrict]
  exact (c.continuousOn.integrableOn_compact (μ := volume.prod volume)
    (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem lift_cell {C : NNReal} {H : ℝ × ℝ → ℝ} {m : ℝ} (h : LipschitzWith C H)
    (px : ∀ x t, H (x+2*π,t) = H (x,t)) (pt : ∀ x t, H (x,t+2*π) = H (x,t)+m)
    (ι : ℝ) : Integrable (fun q => fderiv ℝ H q (ι,1)) angleCell ∧
      (∫ q, fderiv ℝ H q (ι,1) ∂angleCell) = 2*π*m := by
  have int (v : ℝ × ℝ) : Integrable (fun q => fderiv ℝ H q v) angleCell := by
    apply Integrable.mono' (integrable_const ((C : ℝ)*‖v‖))
      (measurable_fderiv_apply_const ℝ H v).aestronglyMeasurable
    exact Eventually.of_forall fun q => ((fderiv ℝ H q).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ h) (norm_nonneg _))
  refine ⟨int _,?_⟩
  obtain ⟨pol,tor⟩ := lift_integrals_ae h px pt
  have le : -π ≤ π := by linarith [pi_pos]
  simp only [intervalIntegral.integral_of_le le] at pol tor
  have ip : (∫ q, fderiv ℝ H q (1,0) ∂angleCell) = 0 := by
    unfold angleCell
    rw [integral_prod_symm _ (int (1,0))]
    exact (integral_congr_ae (ae_restrict_of_ae pol)).trans (integral_zero ..)
  have it : (∫ q, fderiv ℝ H q (0,1) ∂angleCell) = 2*π*m := by
    unfold angleCell
    rw [integral_prod _ (int (0,1))]
    refine (integral_congr_ae (ae_restrict_of_ae tor)).trans ?_
    rw [setIntegral_const,Real.volume_real_Ioc_of_le le,smul_eq_mul]
    ring
  have e : (ι,(1:ℝ)) = ι • ((1,0) : ℝ × ℝ) + (0,1) := by ext <;> simp
  simp only [e,map_add,map_smul,smul_eq_mul]
  rw [integral_add ((int (1,0)).const_mul ι) (int (0,1)),integral_const_mul,ip,it,mul_zero,zero_add]

end PlasmaLean.Circular.Construction.Flow
