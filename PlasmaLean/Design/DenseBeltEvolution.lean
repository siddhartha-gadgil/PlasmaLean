/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.FermionWallPressure
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # The rotating dense electron belt at the material wall

The first test uses a backward free flight. The full pulse test counts
the subsequent returns of a positive initial phase volume. All power
bounds are in watts per square metre.
-/

public section
noncomputable section
namespace PlasmaLean.Design.DenseBeltEvolution
open Real Set

/-- The natural unit of incident flux in the dense belt, using the
pointwise upper bound on the electron mass. -/
theorem belt_unit {mass q₀ : ℝ} (positive : 0 < mass) (massCap : mass ≤ 9.109384e-31)
    (calibrated : q₀ * (0.98 * 19 ^ 2) =
      3 * (4.4e22 : ℝ) ^ 2 / (64 * π * (2 / (6.62607015e-34 : ℝ) ^ 3) * mass ^ 2)) :
    14.25 < q₀ := by
  have m2 := pow_le_pow_left₀ positive.le massCap 2
  have prod := mul_le_mul pi_lt_d6.le m2 (sq_nonneg _) (by norm_num)
  have lower : (14.25 : ℝ) * (0.98 * 19 ^ 2) <
      3 * (4.4e22 : ℝ) ^ 2 / (64 * π * (2 / (6.62607015e-34 : ℝ) ^ 3) * mass ^ 2) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    nlinarith only [prod]
  linarith

/-- The time window of the first flight leaves room on both sides of a
quarter gyroperiod for all radii and all local guide magnitudes tested. -/
theorem turn_sine {θ : ℝ} (phase : θ ∈ Icc 0.87 1.78) : 0.75 < sin θ := by
  have tay := abs_sub_sin_le (0.86 : ℝ)
  rw [abs_of_pos (by norm_num : (0:ℝ) < 0.86)] at tay
  have base' := (abs_le.mp tay).2
  have start : 0.75 < sin (0.86 : ℝ) := by linarith
  by_cases first : θ ≤ π / 2
  · exact start.trans_le (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
      first (by linarith [phase.1]))
  · rw [← sin_pi_sub θ]
    apply start.trans_le (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) _ _)
    · linarith
    · linarith [pi_gt_d6, phase.2]

/-- Directed normal speed after rotating the occupied angular patch. -/
theorem normal_incidence {sinθ cosθ a u : ℝ} (phase : 0.75 ≤ sinθ)
    (cosine : -1 ≤ cosθ) (transverse : 0.49 ≤ a) (tiny : u ∈ Icc 0 0.002) :
    0.34 < u * cosθ + a * sinθ := by
  have h := mul_le_mul_of_nonneg_left cosine tiny.1
  have k := mul_le_mul transverse phase (by norm_num) (by linarith)
  linarith [tiny.2]

/-- The angular and radial volume of a single unreflected patch already
forces a kilowatt-scale instantaneous readout. -/
theorem first_power {unit power : ℝ} (base : 14.25 ≤ unit)
    (counted : unit * (6 * ((8 : ℝ) ^ 6 - 6 ^ 6) / 6) *
      (3 / 2048) * (2 / 3) * 0.34 * 0.999 * (0.95 / 0.98) ≤ power) :
    980 < power := by linarith

/-- The signed transverse invariant gives the same normal speed at each
wall hit and a uniformly transverse first hit. -/
theorem hit_transverse {z : ℝ} (strip : z ∈ Icc (-0.6) 0.8) :
    0.36 ≤ 1 - z ^ 2 := by
  have h := mul_nonneg (show 0 ≤ 0.8 - z by linarith [strip.2])
    (show 0 ≤ z + 0.8 by linarith [strip.1])
  nlinarith

/-- Curvature correction to the tangential speed at a circular cylinder
hit, from the conserved axial canonical angular momentum. -/
theorem cylindrical_pitch {z wall depth azimuth radial : ℝ}
    (strip : z ∈ Icc (-0.6) 0.8) (small : depth ∈ Icc 0 0.00008)
    (along : azimuth ∈ Icc 0 1) (width : radial ∈ Icc 0 1.6)
    (momentum : wall = z - depth * azimuth + depth * radial / 2) :
    wall ∈ Icc (-0.601) 0.801 := by
  have a := mul_le_mul_of_nonneg_left along.2 small.1
  have b := mul_le_mul_of_nonneg_left width.2 small.1
  constructor
  · nlinarith only [momentum, strip.1, small.2, a, mul_nonneg small.1 width.1]
  · nlinarith only [momentum, strip.2, small.2, b, mul_nonneg small.1 along.1]

/-- The cyclotron-circle intersection retains a short enough returning arc
even at the minimum one-millimetre cylinder radius. Distances are scaled
by the wall radius. -/
theorem cylinder_arc_argument {wall radius center opening : ℝ}
    (wallLower : -0.601 ≤ wall) (positive : 0 ≤ radius) (centerLower : 0.9999 ≤ center)
    (circles : opening * center = wall + radius) : -0.602 < opening := by
  by_contra! small
  have product := mul_le_mul_of_nonneg_right small (by linarith : 0 ≤ center)
  linarith

/-- A pair of return times is priced by their mean in optical age. -/
theorem paired_survival {a t u : ℝ} (clock : t + u ≤ 2 * a) :
    2 * exp (-a) ≤ exp (-t) + exp (-u) := by
  have ht := mul_le_mul_of_nonneg_left (add_one_le_exp (a - t)) (exp_pos (-a)).le
  have hu := mul_le_mul_of_nonneg_left (add_one_le_exp (a - u)) (exp_pos (-a)).le
  rw [← exp_add, show -a + (a-t) = -t by ring] at ht
  rw [← exp_add, show -a + (a-u) = -u by ring] at hu
  nlinarith only [ht, hu, mul_le_mul_of_nonneg_left clock (exp_pos (-a)).le]

/-- The finite return sum, with each sampled time paired with a reverse
index, retains its lower bound at a time-dependent nonnegative source. -/
theorem return_sum {ι : Type*} [Fintype ι] (σ : ι ≃ ι) (t : ι → ℝ) {a : ℝ}
    (clock : ∀ i, t i + t (σ i) ≤ 2 * a) :
    Fintype.card ι * exp (-a) ≤ ∑ i, exp (-t i) := by
  have sum := Finset.sum_le_sum (s := Finset.univ) fun i _ => paired_survival (clock i)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_add_distrib,
    σ.sum_comp (fun i => exp (-t i))] at sum
  linarith

theorem finite_gate_survival {a : ℝ} (clock : a ≤ 0.751) : 0.47 < exp (-a) := by
  have one : (0.99249 : ℝ) ≤ exp (-0.751 / 100) := by
    linarith only [add_one_le_exp (-0.751 / 100 : ℝ)]
  have many := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.99249) one 100
  rw [← exp_natCast_mul] at many
  calc (0.47 : ℝ) < 0.99249 ^ 100 := by norm_num
       _ ≤ exp (-0.751) := by
         convert many using 2
         norm_num
       _ ≤ exp (-a) := exp_le_exp.mpr (by linarith)

/-- All geometric and kinetic factors in the forward phase-volume count,
including the tubular Jacobian and the azimuthal integral. -/
theorem mean_cold_power {unit counted : ℝ} (base : 14.25 ≤ unit)
    (population : unit * (6 / 3.142) * (((8 : ℝ) ^ 6 - 6 ^ 6) / 6) *
      (7 / 2048) * (1.4 / 5.2) * 1.72 * 0.999 * (0.95 / 0.98) * 0.99 ≤ counted) :
    1480 < counted := by linarith

theorem nominal_loss_excludes_cap {counted q : ℝ} (cold : 1480 < counted)
    (survives : 0.47 * counted ≤ q) : 695 < q := by linarith

end PlasmaLean.Design.DenseBeltEvolution
