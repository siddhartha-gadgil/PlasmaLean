/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinEnergy

/-! # A calibrated brightness temperature without a Maxwellian hypothesis -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open GraphMetric GraphMetric.Cuts Mild.Pulse.Spatial

namespace Einstein

open Gyro Filter Topology

variable (c : Control) {t : ℝ}

theorem temperature_comparison (h : t ∈ Icc 0 10) :
    temperature c t ∈ Icc (0.62*c.k t) (2/3*c.k t) := by
  have j := Grey.kinetic c h
  have k := c.u_range h
  have p : 0 ≤ c.k t := le_trans (by norm_num) j.1.le
  have r : 0 ≤ coefficient epsVac := le_trans (by norm_num) coefficient_range.1
  obtain ⟨l,u⟩ := kinetic_bounds (c.profile h) mass_pos
  rw [(c.values h).2.1] at l u
  have lo : 0.62*(3*(mass+c.k t)+2*c.u t) ≤ 2*mass+c.k t := by
    have a : 510 < mass := mass_bounds.1
    linarith only [a,j.2,k.2,(c.s.transferred h).1]
  have hi : 2*mass+55 ≤ (2/3)*(3*(mass+c.k t)+2*c.u t) := by
    linarith only [j.1,k.1]
  have b := (mul_le_mul_of_nonneg_left lo p).trans l
  have z := u.trans (mul_le_mul_of_nonneg_left hi p)
  have m := mass_pos
  rw [temperature]
  constructor
  · rw [le_div_iff₀ (response_pos c h),response,gross_eq c h,emission]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left b r]
  rw [div_le_iff₀ (response_pos c h),response,gross_eq c h,emission]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left z r]

theorem temperature_bounds (h : t ∈ Icc 0 10) : temperature c t ∈ Ioo (10.37:ℝ) 21.1 := by
  have k := Grey.kinetic c h
  have j := temperature_comparison c h
  exact ⟨by linarith only [j.1,k.1],by linarith only [j.2,k.2]⟩

theorem temperature_pos (h : t ∈ Icc 0 10) : 0 < temperature c t :=
  lt_trans (by norm_num) (temperature_bounds c h).1

theorem emission_from_temperature (h : t ∈ Icc 0 10) :
    response c t * temperature c t = gross c t :=
  mul_div_cancel₀ _ (response_pos c h).ne'

/-- No choice of photon count enters the point where the signed
exchange switches from cooling to heating. -/
theorem sign (h : t ∈ Icc 0 10) (T : ℝ) :
    (0 < gross c t - T * response c t ↔ T < temperature c t) ∧
    (gross c t - T * response c t = 0 ↔ T = temperature c t) ∧
    (gross c t - T * response c t < 0 ↔ temperature c t < T) := by
  have a := response_pos c h
  rw [temperature,sub_pos,lt_div_iff₀ a,sub_eq_zero,eq_div_iff a.ne',sub_neg,
    div_lt_iff₀ a]
  exact ⟨Iff.rfl,eq_comm,Iff.rfl⟩

end Einstein
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
