/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSurviveResidual

/-! # Physical velocity temperature of the surviving ions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open PlasmaLean.Circular.Construction.Flow.Persist.Burn

variable {m θ : ℝ} {u v : ℝ → Space → ℝ} {t : ℝ}

/-- Integrable pressure and physical velocity moments of one fuel after
weighting by any admissible survival profile. -/
theorem survivor_int (ht : θ ∈ Icc (15:ℝ) 15.01) (hm : 1875000 < restEnergy m)
    (me : Measurable (u t)) (b : ∀ z, u t z ∈ Icc 0.42 1) :
    Integrable (fun z => fuelU m θ z*u t z) (law ht) ∧
    Integrable (fun z => fuelV m θ z*u t z) (law ht) := by
  obtain ⟨_,i,j⟩ := fuel_int ht hm
  have w : ∀ᵐ z ∂law ht, ‖u t z‖ ≤ 1 := by
    filter_upwards with z
    rw [Real.norm_of_nonneg ((by norm_num : (0:ℝ) ≤ 0.42).trans (b z).1)]
    exact (b z).2
  exact ⟨i.mul_bdd me.aestronglyMeasurable w,j.mul_bdd me.aestronglyMeasurable w⟩

/-- One species satisfies the required pressure-to-velocity comparison on
the actual survivors. The factor one half is the initial ion abundance. -/
theorem one_observation (ht : θ ∈ Icc (15:ℝ) 15.01) (hm : 1875000 < restEnergy m)
    (me : Measurable (u t)) (b : ∀ z, u t z ∈ Icc 0.42 1) :
    Observation 1875000 200
      (fuelEnergy (law ht) (fuelU m θ) u t) (fuelEnergy (law ht) (fuelV m θ) u t) := by
  have p (z) : 0 ≤ u t z := (by norm_num : (0:ℝ) ≤ 0.42).trans (b z).1
  obtain ⟨i,j⟩ := survivor_int ht hm me b
  unfold fuelEnergy
  constructor
  · exact div_nonneg (integral_nonneg fun z => mul_nonneg (fuel_order hm θ z).1 (p z))
      (by norm_num)
  · exact div_le_div_of_nonneg_right
      (integral_mono j i fun z => mul_le_mul_of_nonneg_right (fuel_order hm θ z).2.1 (p z))
      (by norm_num)
  · have d := integral_mono (i.sub j) (i.mul_const (200/(1875000+200))) (by
      intro z
      simp only [Pi.sub_apply,← sub_mul,mul_right_comm (fuelU m θ z) (u t z)]
      exact mul_le_mul_of_nonneg_right (fuel_order hm θ z).2.2.2.2 (p z))
    simp only [Pi.sub_apply,integral_sub i j,integral_mul_const] at d
    linarith only [d]

/-- Per-species physical velocity temperature. The lower estimate uses the
bounded-survival covariance inequality for the calibrated quadratic energy. -/
theorem one_temperature (ht : θ ∈ Icc (15:ℝ) 15.01) (a : Launch (law ht) (capped θ))
    (pm : 0 < m) (hm : 1875000 < restEnergy m) (me : Measurable (u t))
    (b : ∀ z, u t z ∈ Icc 0.42 1) (cnt : 0.4348 < fuelCount ht u t) :
    fuelTemp ht m u t ∈ Ioo (2*17/3:ℝ) 17.25 := by
  have pt : 0 < θ := by linarith only [ht.1]
  have stock : 0.8696 < ∫ z, u t z ∂law ht := by
    unfold fuelCount at cnt
    linarith only [cnt]
  have pos : 0 < ∫ z, u t z ∂law ht := lt_trans (by norm_num) stock
  have p (z) : 0 ≤ u t z := (by norm_num : (0:ℝ) ≤ 0.42).trans (b z).1
  have r := fuel_temperature a.integrable a.central a.mean a.variance me (ae_of_all _ b)
    (by linarith only [stock])
  have h : 17.1 < (∫ z, capped θ z*u t z ∂law ht)/(∫ z, u t z ∂law ht) := by
    linarith only [r]
  have j := (survivor_int ht hm me b).2
  have w : ∀ᵐ z ∂law ht, ‖u t z‖ ≤ 1 := ae_of_all _ fun z => by
    rw [Real.norm_of_nonneg (p z)]
    exact (b z).2
  have i := a.integrable.mul_bdd me.aestronglyMeasurable w
  have l := integral_mono_ae (i.const_mul 0.9995) j (by
    filter_upwards [fuel_support ht] with z hz
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (fuel_point pm hm pt hz).2.1 (p z))
  rw [integral_const_mul] at l
  have k := integral_mono_ae j a.integrable (by
    filter_upwards [fuel_support ht] with z hz
    obtain ⟨n,e,q,_⟩ := fuel_order hm θ z
    exact (mul_le_of_le_one_right n (b z).2).trans
      ((e.trans q).trans (fuel_point pm hm pt hz).2.2))
  rw [a.mean] at k
  rw [fuelTemp,fuelEnergy,fuelCount,div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0)]
  constructor
  · have y : 17 < (∫ z, fuelV m θ z*u t z ∂law ht)/(∫ z, u t z ∂law ht) :=
      (lt_div_iff₀ pos).mpr (by linarith only [(lt_div_iff₀ pos).mp h,l,pos])
    linarith only [y]
  · have y : (∫ z, fuelV m θ z*u t z ∂law ht)/(∫ z, u t z ∂law ht) < 25.875 :=
      (div_lt_iff₀ pos).mpr (by linarith only [stock,k])
    linarith only [y]

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
