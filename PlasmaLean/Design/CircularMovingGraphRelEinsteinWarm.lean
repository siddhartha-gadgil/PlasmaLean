/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinRayLoss

/-! # Launch temperature bounds from the two electron populations -/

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

variable (c : Control)

/-- At launch the prescribed pressure almost fixes the relative
weights of the two electron populations, independently of their shapes. -/
theorem launch_kinetic : c.k 0 ∈ Ioo (26.12:ℝ) 26.72 := by
  obtain ⟨l,h,_⟩ := c.p.electrons
  have a := mass_bounds.1
  have b := mass_bounds.2.1
  have hl : 13^2 ≤ 2*(511+24)*(c.p.low.energy-13) := l.lower.trans
    (mul_le_mul_of_nonneg_right (by linarith only [b]) (sub_nonneg.mpr l.below))
  have hh : 31^2 ≤ 2*(511+55)*(c.p.high.energy-31) := h.lower.trans
    (mul_le_mul_of_nonneg_right (by linarith only [b]) (sub_nonneg.mpr h.below))
  have ul : c.p.low.energy ≤ (1+24/(2*(510:ℝ)+24))*13 := by
    refine l.ratio.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) (by norm_num))
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [a])
  have uh : c.p.high.energy ≤ (1+55/(2*(510:ℝ)+55))*31 := by
    refine h.ratio.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) (by norm_num))
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [a])
  have v : 0 ≤ 1-(c.u 0-13)/18 := by linarith only [c.launch,c.fuel.1]
  have w : 0 ≤ (c.u 0-13)/18 := by linarith only [c.launch,c.fuel.2]
  unfold Control.k mix
  constructor
  · linarith only [c.launch,c.fuel.2,mul_le_mul_of_nonneg_left hl v,mul_le_mul_of_nonneg_left hh w]
  linarith only [c.launch,c.fuel.1,mul_le_mul_of_nonneg_left ul v,mul_le_mul_of_nonneg_left uh w]

theorem launch_temperature : temperature c 0 ∈ Ioo (16.4:ℝ) 17.4 := by
  have h : (0:ℝ) ∈ Icc 0 10 := by norm_num
  have j := launch_kinetic c
  have k := c.launch
  have p : 0 ≤ c.k 0 := le_trans (by norm_num) j.1.le
  have r : 0 < coefficient epsVac := lt_of_lt_of_le (by norm_num) coefficient_range.1
  obtain ⟨l,u⟩ := kinetic_bounds (c.profile h) mass_pos
  rw [(c.values h).2.1] at l u
  have lo : 16.4*(3*(mass+c.k 0)+2*c.u 0) < c.k 0*(2*mass+c.k 0) := by
    have a : 510 < mass := mass_bounds.1
    have y := mul_lt_mul_of_pos_left (by linarith only [a,j.1] : 1046 < 2*mass+c.k 0)
      (by linarith only [j.1] : 0 < c.k 0)
    have b : mass < 511 := mass_bounds.2.1
    linarith only [y,b,j.1,j.2,k,c.fuel.1]
  have hi : c.k 0*(2*mass+55) < 17.4*(3*(mass+c.k 0)+2*c.u 0) := by
    have a : 510 < mass := mass_bounds.1
    have b : mass < 511 := mass_bounds.2.1
    linarith only [mul_le_mul_of_nonneg_left b.le p,a,j.1,j.2,k,c.fuel.2]
  have m := mass_pos
  rw [temperature]
  constructor
  · rw [lt_div_iff₀ (response_pos c h),response,gross_eq c h,emission]
    field_simp
    linarith only [lo.trans_le l]
  rw [div_lt_iff₀ (response_pos c h),response,gross_eq c h,emission]
  field_simp
  linarith only [u.trans_lt hi]


end Einstein
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
