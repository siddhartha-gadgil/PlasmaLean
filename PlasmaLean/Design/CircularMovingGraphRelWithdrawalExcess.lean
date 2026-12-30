/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWithdrawalPrefix
public import PlasmaLean.Design.CircularMovingGraphRelWithdrawalMonotone

/-! # Early and late signs of cumulative controller withdrawal net of conversion -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract Fields Real
open scoped NNReal RealInnerProductSpace
open PlasmaLean.Circular.Construction.Flow.Persist.Burn

namespace Control

def excessHeat (c : Control) (t : ℝ) := c.controllerOutput t - c.convertedEnergy t

theorem slope_coeff (c : Control) : c.slope*c.p.ash.pressure - 22.5 ≤ 2.025 := by
  have s : c.slope ∈ Ioo 1 1.09 := c.p.slope
  have i := mul_le_mul s.2.le c.p.helium.2.2.2 c.p.helium.2.2.1 (by norm_num)
  linarith only [i]

end Control

namespace Kernel.Zone

variable {a : Preparation} {c N t : ℝ} (z : Zone a c N)

theorem excess_early (h : t ∈ Ioc 0 3) : 0.19*N*t < z.control.excessHeat t := by
  have p := Ioc_subset_Icc_self h
  have u := Icc_subset_Icc_right (by norm_num : (3:ℝ) ≤ 10) p
  unfold Control.excessHeat
  linarith only [z.weight_early p,z.lost_scaled u,z.burn_cap u,z.carrier_lower u,
    z.control.carrier_balance u,(z.radiated_bounds u).2,mul_pos z.density_positive h.1]

theorem carrier_upper (h : t ∈ Icc 0 10) :
    z.control.carrierDrop t ≤ 1.09*(7.81*N)+2.025*(0.00652*N*t) := by
  have s : z.control.slope ∈ Ioo 1 1.09 := z.control.p.slope
  have m : 0 ≤ z.s.weight t-z.s.lost t := by
    linarith only [z.weight_margin h,mul_nonneg z.density_positive.le h.1]
  have n : z.s.weight t-z.s.lost t ≤ 7.81*N := by
    linarith only [z.weight_cap h,(z.s.lost_bounds h).1,(z.s.counts h).1.1,(z.s.counts h).2.1]
  rw [z.control.carrier_formula]
  exact add_le_add (mul_le_mul s.2.le n m (by norm_num))
    (mul_le_mul z.control.slope_coeff ((z.ash_bounds h).2.trans (z.burn_cap h))
      (z.ash_bounds h).1 (by norm_num))

theorem excess_eight : z.control.excessHeat 8 < -0.26*N := by
  have h : (8:ℝ) ∈ Icc 0 10 := by norm_num
  unfold Control.excessHeat
  linarith only [z.carrier_upper h,z.control.carrier_balance h,(z.radiated_bounds h).1,
    z.density_positive]

theorem excess_rate (h : t ∈ Icc 3 10) :
    z.control.C t - 3*z.s.energy t < -N := by
  have p := Icc_subset_Icc_left (by norm_num : (0:ℝ) ≤ 3) h
  have k : exp (-(3*t)) ≤ 0.0003 :=
    (Real.exp_le_exp.mpr (by linarith only [h.1] : -(3*t) ≤ -9)).trans clock_constants.2.2.2
  have s : z.control.slope ∈ Ioo 1 1.09 := z.control.p.slope
  have g : z.control.r.pressure t-3*z.s.weight t-z.control.r.loss t ≤ 0.007029*N := by
    have f := mul_le_mul_of_nonneg_left k z.density_positive.le
    linarith only [z.pressure_lag p,f,(z.control.r.bounds t p).2.2.2.1,
      (z.control.r.intensity t p).1]
  have a := mul_le_mul_of_nonneg_left g (show 0 ≤ z.control.slope by linarith only [s.1])
  have b := mul_le_mul_of_nonneg_right s.2.le z.density_positive.le
  have e := mul_le_mul z.control.slope_coeff (z.transfer_scaled p)
    (show 0 ≤ z.control.transfer t from (z.s.counts p).1.1) (by norm_num)
  have i := (z.control.switch p).2
  unfold Control.power Control.heat Control.G at i
  rw [show z.control.s.weight = z.s.weight by rfl, show z.control.s.energy = z.s.energy by rfl] at i
  linarith only [i,a,b,e,(z.radiation_scaled p).1,z.density_positive]

end Kernel.Zone

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
