/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.MaxwellFirstContact
public import PlasmaLean.Design.MarkedMagnetCycle
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! # Full-Maxwell first flight and the closed-fuel net-electric pulse goal

A tighter transverse launch cohort and its stopped spatial density price missed
ions in the actual field energy above the vacuum guide. Duration-uniform event
counts charge both early interrupts and material retention. `x` denotes the
reference minor length divided by 0.2 nm. Energy accounts are in keV per
original D–T pair, up to the last conversion to physical joules. -/

public section
namespace PlasmaLean.Design.MaxwellFuelExclusion

/-- The Gaussian probability beyond five thermal momentum units is below 16 ppm
using the radial Mills bound. The transverse Rayleigh tail is independent of position. -/
theorem gaussian_bounds : Real.sqrt (2 / Real.pi) * 5.2 * Real.exp (-12.5) < 0.000016 ∧
    0.9968 ≤ Real.exp (-0.0032) := by
  have hs : Real.sqrt (2 / Real.pi) ≤ 0.8 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by norm_num, (div_le_iff₀ Real.pi_pos).mpr (by linarith only [Real.pi_gt_d2])⟩
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1.25) 7
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3.48)
    (show (3.48 : ℝ) ≤ Real.exp 1.25 by linarith only [h]) 10
  have he : Real.exp 12.5 = (Real.exp 1.25) ^ 10 := by
    convert Real.exp_natCast_mul 10 (1.25 : ℝ) using 1
    norm_num
  rw [← he] at hpow
  constructor
  · rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
    linarith only [hs, hpow]
  · linarith only [Real.add_one_le_exp (-0.0032)]

/-- Transfer the Gaussian launch subset through the Jüttner normalization bound. -/
theorem launch_cohort {cohort Z : ℝ} (hc : 0 ≤ cohort) (hz : Z ≤ 1.000016)
    (mass : Real.exp (-0.0032) - Real.sqrt (2 / Real.pi) * 5.2 * Real.exp (-12.5) ≤ Z * cohort) :
    0.996768 ≤ cohort := by
  linarith only [gaussian_bounds.1, gaussian_bounds.2, mass, mul_le_mul_of_nonneg_right hz hc]

/-- The SI ion interval, active momentum ball, Jüttner normalization and launch velocity
all leave the margins used uniformly on the three minor-radius ranges. -/
theorem ion_constants :
    (692000 : ℝ) ^ 2 * 5.01e-27 < 15 * 1.602176634e-16 ∧
    2.56e-8 / (692000 : ℝ) < 37e-15 ∧
    5.25 * 1.603e-19 * 5.2 * 37e-15 / (3.34e-27 : ℝ) < 0.00005 ∧
    24.3 * ((5.25 : ℝ) / 4.5) ^ 3 < 38.6 ∧
    1 + 15 * (8.1e-6 : ℝ) / 8 + 15 * (8.1e-6) ^ 2 / 16 < 1.000016 ∧
    (0.07999 : ℝ) ^ 2 * (1 + 25 * 8.1e-6) < 0.08 ^ 2 ∧
    1 + 5.25 ^ 2 * (8.1e-6 : ℝ) < 1.001 := by norm_num

/-- Uniform geometric displacement in units of the flight length for all high-repeat cells. -/
theorem transverse_width {N : ℝ} (hN : 2 ^ 45 ≤ N) :
    2 * 1.00034 / 128 + 128 * 5.25 ^ 2 / (2 * (N - 1.00034 - 5.25 * 128)) < 0.015631 := by
  have hd : 0 < 2 * (N - 1.00034 - 5.25 * 128) := by linarith only [hN]
  have h : 128 * 5.25 ^ 2 / (2 * (N - 1.00034 - 5.25 * 128)) < 1e-9 :=
    (div_lt_iff₀ hd).mpr (by linarith only [hN])
  linarith only [h]

/-- Either a normalized momentum departure or a full uninterrupted miss pays the same price.
The guide impulse input covers all scales up to 0.5 nm. -/
theorem missed_flight_price {guide change shift cost : ℝ} (hg : guide ≤ 0.000125)
    (stopped : (0.25 ≤ guide + change ∧ change ^ 2 ≤ cost) ∨
      (0.07999 ≤ 0.015631 + guide / 2 + shift ∧ 3 * shift ^ 2 ≤ cost)) : 0.0124 ≤ cost := by
  rcases stopped with ⟨st, rate⟩ | ⟨st, rate⟩
  · have lo : 0.249875 ≤ change := by linarith
    linarith only [rate, pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.249875) lo 2]
  · have lo : 0.0642965 ≤ shift := by linarith
    linarith only [rate, pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.0642965) lo 2]

/-- Full SI impulse price from the tagged occupation, thermal flight length,
and joint electric and excess magnetic energy. -/
theorem mean_cost {cost U x : ℝ} (hU : 0 ≤ U)
    (occupation : cost ≤ 1.001 * ((2.56e-8 * x) / 15000) ^ 2 * 38.6 *
      (2 * 5e19 * 1.602176634e-16 / 8.85e-12) * U) : cost ≤ 2.038e-7 * (U * x ^ 2) := by
  calc
    _ ≤ _ := occupation
    _ = (1.001 * (2.56e-8 / 15000) ^ 2 * 38.6 *
        (2 * 5e19 * 1.602176634e-16 / 8.85e-12)) * (U * x ^ 2) := by ring
    _ ≤ _ := by
      gcongr
      norm_num

/-- Costly missed paths together with the actual cohort partition. All fractions
are normalized by the initial number of the selected fuel species. -/
theorem contact_account {cohort miss hit interrupted cost U x : ℝ} (hc : 0.996768 ≤ cohort)
    (partition : cohort ≤ miss + hit + interrupted) (price : 0.0124 * miss ≤ cost)
    (budget : cost ≤ 2.038e-7 * (U * x ^ 2)) :
    0.0124 * (0.996768 - hit - interrupted) ≤ 2.038e-7 * (U * x ^ 2) := by
  linarith only [hc, partition, price, budget]

/-- Unit-scale first flight gives a 99.51% contact-or-interrupt floor and an
inverse electromagnetic inventory required to bring that fraction down to 99%. -/
theorem nominal_contact {hit interrupted U : ℝ}
    (h : 0.0124 * (0.996768 - hit - interrupted) ≤ 2.038e-7 * U) :
    (U ≤ 100 → 0.9951 < hit + interrupted) ∧ (hit + interrupted ≤ 0.99 → 411 < U) := by
  constructor <;> intro hh <;> linarith only [h, hh]

/-- A first interrupt before first contact, or a first encounter without sequestration,
pays for every burn on a horizon that ends before the flight deadline. -/
theorem early_fusions {events interrupted hits retained : ℝ} (hi : interrupted ≤ 0.0000925)
    (hh : hits ≤ 1) (lose : 0.995 * hits ≤ retained)
    (count : events ≤ interrupted + (hits - retained)) : events ≤ 0.0050925 := by
  linarith only [hi, hh, lose, count]

/-- For a longer horizon, each permanently retained nucleus can burn zero times. -/
theorem later_fusions {b hit interrupted missCost : ℝ}
    (price : 0.0124 * (0.996768 - hit - interrupted) ≤ missCost)
    (stock : b + 0.995 * hit ≤ 1) :
    (missCost ≤ 2.038e-7 * 100 → interrupted ≤ 0.000037 → b < 0.009888) ∧
    (missCost ≤ 2.038e-7 * 400 → interrupted ≤ 0.000074 →
      0.9901 < hit ∧ b < 0.014831) ∧
    (missCost ≤ 2.038e-7 * 625 → interrupted ≤ 0.0000925 → b < 0.018529) := by
  constructor
  · intro hc hi
    linarith only [price, stock, hc, hi]
  constructor
  · intro hc hi
    constructor <;> linarith only [price, stock, hc, hi]
  · intro hc hi
    linarith only [price, stock, hc, hi]

/-- Even crediting the complete beta heat of every original triton, the
0.5 nm branch fails each predeclared strictly positive net-electric objective.
The normalizing factor is joules per keV times the initial number of pairs. -/
theorem no_net_goal {b hit interrupted U heat efficiency draw unitNet scale net target : ℝ}
    (flight : b ≤ 0.0050925 ∨ (0.0124 * (0.996768 - hit - interrupted) ≤ 2.038e-7 * 625 ∧
      interrupted ≤ 0.0000925 ∧ b + 0.995 * hit ≤ 1))
    (hot : 90 ≤ U) (energy : heat ≤ U + 18400 * b + 18.7) (hh : 0 ≤ heat)
    (hη : efficiency ≤ 0.4) (paid : 2 * U ≤ draw) (cycle : unitNet ≤ efficiency * heat - draw)
    (hs : 0 < scale) (units : net = scale * unitNet) (ht : 0 < target)
    (maintained : Prop) (fusion start sustain : ℝ) : unitNet < -0.14 ∧
    ¬ (Contract.PulseGoal.netElectric target ht).Met maintained fusion start sustain net := by
  have hb : b < 0.018529 := by
    rcases flight with early | ⟨price, hi, stock⟩
    · linarith only [early]
    · exact (later_fusions price stock).2.2 le_rfl hi
  have hn : unitNet < -0.14 := by
    linarith only [hb, hot, energy, mul_le_mul_of_nonneg_right hη hh, paid, cycle]
  refine ⟨hn, ?_⟩
  intro hgoal
  have hneg := mul_neg_of_pos_of_neg hs (show unitNet < 0 by linarith only [hn])
  exact (not_lt_of_ge (ht.trans_le hgoal.2).le) (units ▸ hneg)

/-- At 7 km the two round torus volume comparisons leave over 273000 nominal
pairs at the minimum repeat count. The finite-inventory test is inactive here. -/
theorem inventory_example :
    (7000 : ℝ) / 2 ^ 45 ≤ 2e-10 ∧
    273000 < 5e19 * (2 * Real.pi ^ 2 * 7000 * (0.99966 * 7000 / 2 ^ 45) ^ 2) ∧
    5e19 * (2 * Real.pi ^ 2 * 7000 * (1.00034 * 7000 / 2 ^ 45) ^ 2) < 274000 := by
  have lo := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3.1415) Real.pi_gt_d4.le 2
  have hi := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 2
  refine ⟨by norm_num, ?_, ?_⟩
  · linarith only [lo]
  · linarith only [hi]

/-- In N-267's separate bounded-field launch, retaining the exponential survival
instead of its first-degree bound covers even the entire unused-tritium beta stock. -/
theorem earlier_cap_cycle {b net : ℝ}
    (stock : b + 0.995 * 0.9973 * Real.exp (-0.011) ≤ 1)
    (cycle : net ≤ 7360 * b - 144 + 0.4 * 18.7) : net < -0.0405 := by
  have step : (1 - 0.011 / 64 : ℝ) ≤ Real.exp (-0.011 / 64) := by
    linarith only [Real.add_one_le_exp (-0.011 / 64)]
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 - 0.011 / 64) step 64
  have he : Real.exp (-0.011) = (Real.exp (-0.011 / 64)) ^ 64 := by
    convert Real.exp_natCast_mul 64 (-0.011 / 64 : ℝ) using 1
    norm_num
  rw [← he] at hp
  have floor : (0.989059 : ℝ) < (1 - 0.011 / 64) ^ 64 := by norm_num
  linarith only [floor, hp, stock, cycle]

end PlasmaLean.Design.MaxwellFuelExclusion
