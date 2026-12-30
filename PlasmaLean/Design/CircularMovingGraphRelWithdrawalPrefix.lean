/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWithdrawalRadiation

/-! # Controller withdrawal and total thermal loss throughout the homogeneous burn -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract Fields Real
open scoped NNReal RealInnerProductSpace
open PlasmaLean.Circular.Construction.Flow.Persist.Burn

namespace Kernel.Zone

variable {a : Preparation} {c N t : ℝ} (z : Zone a c N)

theorem carrier_lower (h : t ∈ Icc 0 10) :
    z.s.weight t - z.s.lost t - 0.003*z.s.burn t ≤ z.control.carrierDrop t := by
  rw [z.control.carrier_formula]
  have s : z.control.slope ∈ Ioo 1 1.09 := z.control.p.slope
  have l : 0 ≤ z.s.weight t-z.s.lost t := by
    linarith only [z.weight_margin h,mul_nonneg z.density_positive.le h.1]
  have a := le_mul_of_one_le_left l s.1.le
  have b := mul_le_mul_of_nonneg_right
    (z.control.helium_mean.le.trans
      (le_mul_of_one_le_left z.control.p.helium.2.2.1 s.1.le)) (z.ash_bounds h).1
  rw [show z.control.s.weight = z.s.weight by rfl, show z.control.s.lost = z.s.lost by rfl]
  linarith only [a,b,(z.ash_bounds h).2]

theorem net_cooling (h : t ∈ Ioc 0 10) : 0.038*N*t < z.control.carrierDrop t := by
  have p := Ioc_subset_Icc_self h
  linarith only [z.carrier_lower p,z.weight_margin p,z.burn_cap p,
    mul_pos z.density_positive h.1]

theorem controller_floor (h : t ∈ Icc 0 10) :
    3555.997*z.s.burn t - 2.0145*N*t ≤ z.control.controllerOutput t := by
  linarith only [z.control.carrier_balance h,z.carrier_lower h,z.conversion_weight h,
    z.lost_scaled h,(z.radiated_bounds h).2]

theorem controller_amount (h : t ∈ Ioc 0 10) :
    16.40*N*t < z.control.controllerOutput t := by
  have p := Ioc_subset_Icc_self h
  linarith only [z.controller_floor p,z.burn_floor p,mul_pos z.density_positive h.1]

theorem controller_events (h : t ∈ Ioc 0 10) :
    3150*z.s.burn t + 0.088*N*t < z.control.controllerOutput t := by
  have p := Ioc_subset_Icc_self h
  linarith only [z.controller_floor p,z.burn_floor p,mul_pos z.density_positive h.1]

theorem controller_share (h : t ∈ Ioc 0 10) :
    0.9*z.control.convertedEnergy t + 0.088*N*t < z.control.controllerOutput t := by
  have e := z.deposit (Ioc_subset_Icc_self h)
  change 0.0111*t ≤ 3500*z.s.burn t - z.control.convertedEnergy t at e
  linarith only [z.controller_events h,e,h.1]

/-- In either zone the carrier and total heat inequalities apply to
the same electron kinetic energy and converted helium count. -/
theorem withdrawal_prefix (h : t ∈ Ioc 0 10) :
    max (14.75*t) (3150*z.s.burn t + 0.07*t) < z.control.controllerOutput t ∧
    0.9*z.control.convertedEnergy t < z.control.controllerOutput t ∧
    0.03*t < z.control.controllerOutput t + z.control.radiatedEnergy t -
      z.control.convertedEnergy t ∧
    0.03*t < z.control.k 0 - (z.control.k t + 22.5*z.control.ash t) := by
  have n := mul_le_mul_of_nonneg_right z.density.1 h.1.le
  have q : 0.03*t < z.control.carrierDrop t := by
    linarith only [n,h.1,z.net_cooling h]
  refine ⟨max_lt ?_ ?_,?_,?_,q⟩
  · linarith only [n,h.1,z.controller_amount h]
  · linarith only [n,h.1,z.controller_events h]
  · linarith only [n,h.1,z.controller_share h]
  · rwa [z.control.carrier_balance (Ioc_subset_Icc_self h)]

end Kernel.Zone

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
