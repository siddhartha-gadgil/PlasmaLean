/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Circular.AmplitudeReference
public import Mathlib.MeasureTheory.Measure.Prod
public import PlasmaLean.Theory.Circular.ThermalWeight
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Thermal birth measure under a positive field scaling -/

public section
namespace PlasmaLean.Circular
open MeasureTheory Set
open scoped Topology

open PlasmaLean.Fields PlasmaLean.Contract PlasmaLean.Kinetic.GCLittlejohn

variable {L : ℝ}

theorem rescaleBirth_volume (hL : 0 < L) :
    (volume : Measure GCBirth).map (rescaleBirth L) = ENNReal.ofReal L • volume := by
  let f := fun x : ℝ => x * L⁻¹
  have mf : Measurable f := by unfold f; fun_prop
  have eq : rescaleBirth L = Prod.map id (Prod.map id f) := by
    funext ⟨x,v,μ⟩
    simp [rescaleBirth,f,div_eq_mul_inv]
  have real : Measure.map f volume = ENNReal.ofReal L • volume := by
    simpa [f,abs_of_pos hL] using Real.map_volume_mul_right (inv_ne_zero hL.ne')
  rw [eq]
  change Measure.map _ ((volume : Measure Space).prod
    ((volume : Measure ℝ).prod (volume : Measure ℝ))) = _
  rw [← Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap mf),
    ← Measure.map_prod_map _ _ measurable_id mf,Measure.map_id,Measure.map_id,real,
    Measure.prod_smul_right,Measure.prod_smul_right]
  rfl

theorem thermalWeight_rescale (hL : 0 < L) (B : Space → Space) (m T : ℝ) (b : GCBirth) :
    thermalWeight (L • B) m T (rescaleBirth L b) = L * thermalWeight B m T b := by
  unfold thermalWeight
  rw [rescaleBirth_energy hL]
  simp [rescaleBirth,norm_smul,abs_of_pos hL,mul_assoc]

/-- The field-strength factor in the density exactly compensates for the
change of the magnetic moment coordinate. -/
theorem thermalMeasure_rescale (hL : 0 < L) (B : Space → Space) (m T : ℝ) :
    (thermalMeasure B m T).map (rescaleBirth L) = thermalMeasure (L • B) m T := by
  have e : MeasurableEmbedding (rescaleBirth L) := (rescaleBirthHomeomorph hL).measurableEmbedding
  let g := fun b => ENNReal.ofReal (thermalWeight (L • B) m T b)
  ext s hs
  rw [Measure.map_apply e.measurable hs,thermalMeasure,thermalMeasure,
    withDensity_apply _ (e.measurable hs),withDensity_apply _ hs]
  have h := e.lintegral_map (μ := volume.restrict (rescaleBirth L ⁻¹' s)) g
  rw [← Measure.restrict_map e.measurable hs,rescaleBirth_volume hL,Measure.restrict_smul,
    lintegral_smul_measure] at h
  simp only [g,thermalWeight_rescale hL,ENNReal.ofReal_mul hL.le,smul_eq_mul] at h
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_ne_zero_iff.mpr hL)
    ENNReal.ofReal_ne_top).mp h.symm

end PlasmaLean.Circular
