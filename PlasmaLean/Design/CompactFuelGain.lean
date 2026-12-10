/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.MarkedMagnetCycle
import Mathlib.Tactic

/-! # Compact-vessel first contacts, fuel inventories and cycle electricity

The first-flight and thermal estimates in N-267 supply the component bounds.
Permanent material sequestration, conditional collision survival, and a passive
neutron calorimeter are independent physical boundary data.
-/

public section
namespace PlasmaLean.Design.CompactFuelGain

/-- Strict transverse-speed margins for the two kinetic-energy bins, using the
relativistic first-flight projection in N-262. -/
theorem transverse_margins :
    (0.0355 + 0.000001 + (0.031 + 0.001 * (1 + 0.031)) / 2 : ℝ) < 0.052 ∧
    (0.0355 + 0.000001 + (0.151 + 0.0022 * (1 + 0.151)) / 2 : ℝ) < 0.115 := by
  norm_num

/-- Exact spherical cone fractions at the two transverse thresholds. -/
theorem cone_misses :
    1 - Real.sqrt (1 - (0.052 : ℝ) ^ 2) < 0.00136 ∧
    1 - Real.sqrt (1 - (0.115 : ℝ) ^ 2) < 0.0067 := by
  constructor
  · have h := Real.sq_sqrt (by norm_num : 0 ≤ 1 - (0.052 : ℝ) ^ 2)
    nlinarith only [h, Real.sqrt_nonneg (1 - (0.052 : ℝ) ^ 2)]
  · have h := Real.sq_sqrt (by norm_num : 0 ≤ 1 - (0.115 : ℝ) ^ 2)
    nlinarith only [h, Real.sqrt_nonneg (1 - (0.115 : ℝ) ^ 2)]

/-- A low-speed rejection and two disjoint speed bands with independent
isotropic directions. All inputs are number fractions. -/
theorem two_bin_contact {slow mid missed : ℝ} (hs : slow ≤ 0.00117) (hm : mid ≤ 0.013)
    (h : missed ≤ slow + mid * 0.0067 + 0.00136) : 0.9973 < 1 - missed := by
  linarith only [hs, hm, h]

/-- Permanent losses and new available stock bound all future burns of one
species. Each count is normalized by its original inventory. -/
theorem stock_after_contact {eligible collisionFree retention fresh burns : ℝ}
    (h : burns + eligible * collisionFree * retention ≤ 1 + fresh) :
    burns ≤ 1 - eligible * collisionFree * retention + fresh := by linarith

/-- Uniform integrated conditional hazard at most 0.011 leaves at least the
uninterrupted fraction used by the retaining-stock estimate. -/
theorem interrupt_survival {dose survival : ℝ} (hd : dose ≤ 0.011)
    (hs : Real.exp (-dose) ≤ survival) : 0.989 ≤ survival := by
  linarith only [hd, Real.add_one_le_exp (-dose), hs]

/-- For the stated interrupt and retention bounds, even burning every other
nucleus cannot consume four percent of the initial stock without new fuel. -/
theorem retaining_stock {eligible collisionFree retention fresh burns : ℝ}
    (hc : 0.9973 ≤ eligible) (hf : 0.989 ≤ collisionFree) (hr : 0.995 ≤ retention)
    (h : burns + eligible * collisionFree * retention ≤ 1 + fresh) :
    burns < 0.01861 + fresh := by
  have hp : (0.9973 : ℝ) * 0.989 * 0.995 ≤ eligible * collisionFree * retention := by
    gcongr
  linarith only [hp, h]

/-- At the two N-264 efficiency ceilings, a retaining isolated cohort costs
more electricity than its complete thermal and nuclear inventories return. -/
theorem retaining_cycle {b U heat η draw surplus : ℝ} (hb : b ≤ 0.01861)
    (hu : 90 ≤ U) (hq : heat ≤ 18400 * b + U) (hh : 0 ≤ heat)
    (hη : η ≤ 0.4) (hstart : 2 * U ≤ draw) (hnet : surplus ≤ η * heat - draw) :
    surplus < -7 := by
  linarith only [MarkedMagnetCycle.all_product_gate hu hq hh hη hstart hnet, hb]

/-- A specified initial or replenished indigenous reaction-rate density and
the complete toroidal volume cap give an all-duration event-rate ceiling. -/
theorem whole_vessel_rate {vol rate : ℝ} (hv : vol ≤ 8.91e-14)
    (h : rate ≤ (5e19 : ℝ) ^ 2 * 1.7831e-21 * vol) : rate < 398000 := by
  linarith only [hv, h]

/-- The volume and boundary-area estimates both already count every cell.
The second inequality is a total heat-production rate per unit actual area. -/
theorem facility_heat {rate power area vol : ℝ} (hr : rate ≤ 398000)
    (hpow : power ≤ rate * (18400 * 1.602176634e-16))
    (ha : 0 < area) (hv : 1.99 * vol ≤ 21.25e-9 * area)
    (h : rate ≤ (5e19 : ℝ) ^ 2 * 1.7831e-21 * vol) :
    power < 1.18e-6 ∧ power < 0.141 * area := by
  constructor <;> linarith only [hr, hpow, ha, hv, h]

/-- A radial momentum law in orthonormal tangential/normal coordinates obeys
specular reflection. Its paired signed flux vanishes for every energy weight. -/
theorem specular_flux (radial : ℝ → ℝ) (transverseSq pn weight : ℝ) :
    radial (transverseSq + (-pn) ^ 2) = radial (transverseSq + pn ^ 2) ∧
    weight * pn * radial (transverseSq + pn ^ 2) +
      weight * (-pn) * radial (transverseSq + (-pn) ^ 2) = 0 := by
  simp only [neg_sq, true_and]
  ring

/-- This is the one-way electron incidence at startup, with no implication
about accommodation at an ideal specular surface. Units are W/m². -/
theorem incident_electron_power {oneWay : ℝ}
    (h : (1e20 : ℝ) / 4 * 0.59 * (10 * 1.602176634e-16) * 5.7e7 ≤ oneWay) :
    1.3e12 < oneWay := by linarith only [h]

/-- A fixed kinetic-energy response and the post-gate flight allowance bound
the heat store even if fresh reactions continue while neutrons arrive. -/
theorem neutron_heat_capacity {extra heat : ℝ}
    (hmore : extra ≤ 0.09 * 0.5e-6)
    (hheat : heat ≤ 0.90 * (0.04 + extra) * 18000) : heat < 649 := by
  linarith only [hmore, hheat]

/-- Neutron-only passive capture and a paid hot start suffice for a positive
cycle target when the full remaining electrical draw obeys the separate cap.
Inputs are keV per actual initially loaded pair. -/
theorem specular_cycle {neutron heat startup aux net : ℝ}
    (hn : 0.04 * (13.47 * 1000) ≤ neutron) (hc : 0.90 * neutron ≤ heat)
    (hu : startup ≤ 94) (ha : aux ≤ 5)
    (hnet : 0.4 * heat - 2 * startup - aux ≤ net) : 0.96 < net := by
  linarith only [hn, hc, hu, ha, hnet]

/-- The positive cycle inequality composes with a separately checked
maintenance predicate and the project's dimensional pulse-goal interface. -/
theorem specular_goal {pairsJ net : ℝ} (hp : 0 < pairsJ) (hn : 0.96 < net)
    {maintained : Prop} (hm : maintained) (fusion startup sustain : ℝ) :
    (Contract.PulseGoal.netElectric (0.96 * pairsJ) (mul_pos (by norm_num) hp)).Met
      maintained fusion startup sustain (net * pairsJ) :=
  ⟨hm, (mul_lt_mul_of_pos_right hn hp).le⟩

end PlasmaLean.Design.CompactFuelGain
