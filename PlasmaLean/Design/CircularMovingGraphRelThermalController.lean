/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelThermalKinetic

/-! # Preparation headroom and the positive cooling switch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

/-- Uniform real kinetic-energy bound for any of the pressure-calibrated mixtures. -/
theorem mix_kinetic_bound {low high u : ℝ}
    (hl : KineticProfile (restEnergy Bosch.electron) 24 13 low)
    (hh : KineticProfile (restEnergy Bosch.electron) 55 31 high)
    (hu : u ∈ Icc 13 31) :
    u ≤ mix u low high ∧ mix u low high ≤ (1+55/1075)*u := by
  have m := mass_bounds.1
  have bound : 24/(2*restEnergy Bosch.electron+24) ≤ 55/1075 := by
    rw [div_le_div_iff₀ (by linarith only [m]) (by norm_num)]
    linarith only [m]
  have bound' : 55/(2*restEnergy Bosch.electron+55) ≤ 55/1075 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [m])
  have l : low ≤ (1+55/1075)*13 :=
    hl.ratio.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl bound) (by norm_num))
  have h : high ≤ (1+55/1075)*31 :=
    hh.ratio.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl bound') (by norm_num))
  have p : 0 ≤ 1-(u-13)/18 := by linarith only [hu.2]
  have q : 0 ≤ (u-13)/18 := by linarith only [hu.1]
  unfold mix
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hl.below p,mul_le_mul_of_nonneg_left hh.below q]
  · linarith only [mul_le_mul_of_nonneg_left l p,mul_le_mul_of_nonneg_left h q]

/-- The initial physical fuel and electron energies fit inside the 50 keV preparation
charge. Charging the difference as a preparation loss does not increase inventory. -/
theorem PressureStock.preparation (s : PressureStock) {low high fuelK : ℝ}
    (hl : KineticProfile (restEnergy Bosch.electron) 24 13 low)
    (hh : KineticProfile (restEnergy Bosch.electron) 55 31 high) (hf : fuelK ≤ 22.5) :
    fuelK + mix (48-s.launchFuel) low high < 49.316 := by
  have i : 48-s.launchFuel ∈ Icc 13 31 := by
    constructor <;> linarith only [s.launch_bound.1,s.launch_bound.2]
  linarith only [hf,(mix_kinetic_bound hl hh i).2,s.launch_bound.1]

/-- Electron kinetic-energy range for evaluating the specified radiation closure. -/
theorem PressureStock.kinetic (s : PressureStock) {low high : ℝ}
    (hl : KineticProfile (restEnergy Bosch.electron) 24 13 low)
    (hh : KineticProfile (restEnergy Bosch.electron) 55 31 high) :
    mix s.electron low high ∈ Ioo 16.74 31.65 := by
  have i : s.electron ∈ Icc 13 31 := by
    constructor <;> linarith only [s.range.1,s.range.2,s.fast_bound.1]
  obtain ⟨p,q⟩ := mix_kinetic_bound hl hh i
  exact ⟨s.range.1.trans_le p,by linarith only [q,s.range.2,s.fast_bound.1]⟩

/-- Margin for the switch on the reference states. R is the event rate, Y and L
are birth and fuel-loss pressure moments, P and H are the pressure and kinetic
transfer rates, A is the slow ash pressure moment, J the ash production rate and
B the radiation rate. The kinetic solution must supply these rate bounds. -/
theorem cooling_margin {N R Y L P H A J B slope : ℝ}
    (density : 0.9 ≤ N) (events : 0.0037 ≤ R) (birth : 3556*R ≤ Y) (loss : L ≤ 400*R)
    (tr : P ≤ H) (cap : H ≤ 23.43) (ash : 0 ≤ A) (count : J ∈ Icc 0 0.00652)
    (radiation : B < 1.8) (response : slope ∈ Ioo 1 1.09) :
    6.85 < N*((H-22.5*J) - slope*(L-Y+P-A*J) - B) := by
  have p : 0 < slope := by linarith only [response.1]
  have y : 0 ≤ Y-L := by linarith only [events,birth,loss]
  have w := mul_le_mul_of_nonneg_right response.1.le y
  have f := mul_le_mul_of_nonneg_left tr p.le
  have g : slope*P ≤ H+0.09*23.43 := by
    have z := mul_le_mul cap (show slope-1 ≤ 0.09 by linarith only [response.2])
      (by linarith only [response.1] : 0 ≤ slope-1) (by norm_num : (0:ℝ) ≤ 23.43)
    linarith only [z,f]
  have e : 7.62 < (H-22.5*J)-slope*(L-Y+P-A*J)-B := by
    linarith only [w,g,count.2,events,birth,loss,radiation,
      mul_nonneg (mul_nonneg p.le ash) count.1]
  exact lt_of_lt_of_le (by norm_num : (6.85:ℝ) < 0.9*7.62)
    (mul_le_mul density e.le (by norm_num) (by linarith only [density]))

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
