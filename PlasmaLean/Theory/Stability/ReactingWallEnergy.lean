/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic

/-!
# Rigid-wall perturbation energy on a homogeneous, reacting trajectory

The manuscript derives the spatial weak pairing from ideal induction and the
pressure-source fluid equations. Here we check its energy terms, the kinetic
sign comparisons and the bounds for all spatial modes.
-/

public section
namespace PlasmaLean.Stability.ReactingWallEnergy

open MeasureTheory Set

/-- Frozen ideal potential energy after integration by parts on a fixed wall.
The two scalar functions denote |curl(ξ×H)| and div ξ. -/
theorem frozen_nonnegative {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (mag div : X → ℝ) {permeability γ p : ℝ} (hm : 0 < permeability)
    (hγ : 0 ≤ γ) (hp : 0 ≤ p) :
    0 ≤ ∫ x, (mag x ^ 2 / permeability + γ * p * div x ^ 2) / 2 ∂μ := by
  apply integral_nonneg
  intro x
  change 0 ≤ (mag x ^ 2 / permeability + γ * p * div x ^ 2) / 2
  positivity

/-- The pressure-coordinate rate in the externally programmed model. Radiation
has local square-root pressure feedback. Its entire logarithmic contribution cancels. -/
theorem programmed_coefficient {p target ν A C dp : ℝ} (hp : 0 < p)
    (rate : dp = ν * (target - p) + A - C) :
    2 * (-ν - C / (2 * p)) - dp / p = -(ν * (target + p) + A) / p := by
  rw [rate]
  field_simp
  ring

/-- A variable growth budget, also applicable to signed comparison functions.
The integrating factor uses its actual primitive across the pulse. -/
theorem growth_budget {T : ℝ} {E J dE dJ : ℝ → ℝ}
    (ce : ContinuousOn E (Icc 0 T)) (cj : ContinuousOn J (Icc 0 T))
    (de : ∀ t ∈ Ioo 0 T, HasDerivAt E (dE t) t)
    (dj : ∀ t ∈ Ioo 0 T, HasDerivAt J (dJ t) t)
    (rate : ∀ t ∈ Ioo 0 T, dE t ≤ dJ t * E t) (zero : J 0 = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) : E t ≤ Real.exp (J t) * E 0 := by
  have ant : AntitoneOn (fun x => Real.exp (-J x) * E x) (Icc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      ((Real.continuous_exp.comp_continuousOn cj.neg).mul ce)
      (f' := fun x => Real.exp (-J x) * (-dJ x) * E x + Real.exp (-J x) * dE x)
    · intro x hx
      rw [interior_Icc] at hx
      exact (((dj x hx).neg.exp).mul (de x hx)).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      nlinarith only [mul_le_mul_of_nonneg_left (rate x hx) (Real.exp_nonneg (-J x))]
  have h := ant (show 0 ∈ Icc 0 T from ⟨le_rfl, ht.1.trans ht.2⟩) ht ht.1
  change Real.exp (-J t) * E t ≤ Real.exp (-J 0) * E 0 at h
  rw [zero, neg_zero, Real.exp_zero, one_mul] at h
  have h' := mul_le_mul_of_nonneg_left h (Real.exp_nonneg (J t))
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h'

/-- The analytic gamma-moment lower bound for the derivative of a thermal
electron's kinetic-minus-half-pressure defect in the 15–44 keV reference range. -/
theorem electron_defect_slope :
    (0.08 :ℝ) < (15 / 512) * (15 / 4 - 2 * (15 / 512) * (105 / 8)) := by norm_num

/-- Restoring the common target increases its total pressure defect faster
than any direct reaction contribution. Rates use keV per original pair. -/
theorem target_outruns_birth {burn θdot targetDot Udot : ℝ} (hb : 0 ≤ burn)
    (hu : 1030 * burn ≤ Udot) (hc : Udot ≤ 12 * θdot)
    (ht : 2 * 0.08 * θdot - 0.01 * burn ≤ targetDot) :
    6.1 * burn ≤ targetDot := by linarith

/-- The largest source block from compression and density-squared heating
has eigenvalue sqrt(5/2) for gamma=5/3. The rational factor bounds it above. -/
theorem source_block {k : ℝ} (hk : k ^ 2 = 1.5) (x y : ℝ) :
    x ^ 2 - y ^ 2 + 2 * k * x * y ≤ 1.582 * (x ^ 2 + y ^ 2) := by
  have hsq : k ^ 2 * x ^ 2 = 1.5 * x ^ 2 := by rw [hk]
  nlinarith only [sq_nonneg (2.582 * y - k * x), hsq, sq_nonneg x]

/-- Density feedback, all collision frequencies: the two perturbation
coordinates are normalized relative density and relative temperature. -/
theorem responsive_block {k ν M H C d : ℝ} (hk : k ^ 2 = 1.5) (hk0 : 0 ≤ k)
    (hν : 0 ≤ ν) (hM : 0 ≤ M) (hM' : M ≤ 1) (hc : 0 ≤ C)
    (hCH : C ≤ H) (hd : 0 ≤ d) (x y : ℝ) :
    (ν * (M - 1) + H - C - 2 * d) * x ^ 2 + (-ν * (M + 1) - H) * y ^ 2 +
      2 * k * (H - C + d) * x * y ≤ (1.582 * H + 0.582 * d) * (x ^ 2 + y ^ 2) := by
  have hr := source_block hk |x| |y|
  rw [sq_abs, sq_abs, mul_assoc (2 * k), ← abs_mul] at hr
  have hm := source_block hk |y| |x|
  rw [sq_abs, sq_abs, mul_assoc (2 * k), ← abs_mul, mul_comm y x] at hm
  have hcross : (H - C + d) * (x * y) ≤ (H + d) * |x * y| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  have hx := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hν (sub_nonpos.mpr hM')) (sq_nonneg x)
  have hy := mul_nonneg (mul_nonneg hν (show 0 ≤ M + 1 by linarith)) (sq_nonneg y)
  nlinarith only [hx, hy, mul_nonneg hc (sq_nonneg x),
    mul_le_mul_of_nonneg_left hcross (show 0 ≤ 2 * k by positivity),
    mul_le_mul_of_nonneg_left hr (hc.trans hCH), mul_le_mul_of_nonneg_left hm hd]

/-- Upper bounds for the two normalized integrated heating budgets, using
the improving lower pressure along the trajectory. -/
theorem burn_logs :
    Real.log (1 + 1030 * 0.04 / 74) < 0.443 ∧ Real.log (1 + 2020 * 0.04 / 74) < 0.740 := by
  constructor
  · apply (Real.log_lt_iff_lt_exp (by norm_num)).2
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 :ℝ) ≤ 0.443) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  · apply (Real.log_lt_iff_lt_exp (by norm_num)).2
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 :ℝ) ≤ 0.740) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith

/-- Whole-pulse energy amplification ceilings 17 and 11 at doubled and
nominal cooling. Multipliers are for squared-norm energy, not amplitude. -/
theorem burn_amplification :
    Real.exp (1.582 * (4110 / 1030) * 0.443 + 0.582 * 0.009) < 17 ∧
    Real.exp (1.582 * (4110 / 2020) * 0.740 + 0.582 * 0.009) < 11 := by
  have he : Real.exp 3 < (2.719 :ℝ) ^ 3 := by
    have ee : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [show (3 :ℝ) = (1 + 1) + 1 by norm_num, Real.exp_add, Real.exp_add]
      ring
    rw [ee]
    gcongr
    linarith only [Real.exp_one_lt_d9]
  have divBound (x y C : ℝ) (hs : x + y ≤ 3)
      (low : (2.719 :ℝ) ^ 3 ≤ C * Real.exp y) : Real.exp x < C := by
    apply (lt_of_mul_lt_mul_right ?_ (Real.exp_nonneg y))
    rw [← Real.exp_add]
    exact ((Real.exp_le_exp.mpr hs).trans_lt he).trans_le low
  constructor
  · apply divBound _ 0.19 17 (by norm_num)
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 :ℝ) ≤ 0.19) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  · apply divBound _ 0.61 11 (by norm_num)
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 :ℝ) ≤ 0.61) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith

end PlasmaLean.Stability.ReactingWallEnergy
