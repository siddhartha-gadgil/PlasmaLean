/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.AngularWallBudget
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # Minimum angular degree for a low-power wall trace

A positive trigonometric polynomial has a finite Fejér–Riesz factor.
Its squared peak, combined with a cumulative angular bound, limits the
pressure trace that can be represented with a finite angular degree.
-/

public section
noncomputable section
namespace PlasmaLean.Design.AngularWallDegree
open MeasureTheory Set Real

/-- Squared peak bound on the values of an n-term Fejér–Riesz factor.
The squared coefficient norms integrate to the Fourier mean. -/
theorem factor_peak {n : ℕ} (z : Fin n → ℂ) :
    ‖∑ i, z i‖ ^ 2 ≤ (n : ℝ) * ∑ i, ‖z i‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ z) 2
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖z i‖)
    (fun _ : Fin n => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at cs
  linarith

/-- The near-equator pointwise density bound from an angular polynomial
peak and a belt whose squared cosine weight is at least h. -/
theorem belt_density {A weight h L : ℝ} (ha : 0 ≤ A) (hh : 0 < h) (hw : h ≤ weight)
    (bound : weight * A ≤ (L + 4) / Real.pi) : A ≤ (L + 4) / (Real.pi * h) := by
  have hprod := mul_le_mul_of_nonneg_right hw ha
  apply (le_div_iff₀ (mul_pos pi_pos hh)).mpr
  have p := (le_div_iff₀ pi_pos).mp bound
  have pp := mul_le_mul_of_nonneg_right hprod pi_pos.le
  linarith

/-- Squaring the denominator-free Rayleigh bound on each positivity block
is unnecessary: their nonnegative moment contributions simply add. -/
theorem positivity_blocks {lo m₁ m₂ n₁ n₂ : ℝ} (one : lo * n₁ ≤ m₁)
    (two : lo * n₂ ≤ m₂) : lo * (n₁ + n₂) ≤ m₁ + m₂ := by linarith

/-- The integral needed for a fractional angular moment after the
substitution u=z³. It includes a total variation deficit 1-q. -/
theorem fractional_kernel (q C w : ℝ) :
    (∫ z in (0 : ℝ)..w, 2 * z * (q - C * z ^ 3)) =
      q * w ^ 2 - 2 * C * w ^ 5 / 5 := by
  simp_rw [show ∀ z : ℝ, 2 * z * (q - C * z ^ 3) = (2 * q) * z - (2 * C) * z ^ 4
    by intro z; ring]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  norm_num
  ring

/-- A bounded density or a total-variation approximation to one limits
the complete integrated tail. Here C*w³=q and q=1-TV. -/
theorem fractional_tail (tail : ℝ → ℝ) {q C w J : ℝ} (hw : 0 ≤ w)
    (cut : C * w ^ 3 = q)
    (hi : IntervalIntegrable (fun z => 2 * z * tail z) volume 0 w)
    (lower : ∀ z ∈ Icc (0 : ℝ) w, q - C * z ^ 3 ≤ tail z)
    (layer : (∫ z in (0 : ℝ)..w, 2 * z * tail z) ≤ J) : 3 * q * w ^ 2 / 5 ≤ J := by
  have cmp := intervalIntegral.integral_mono_on hw (Continuous.intervalIntegrable
    (show Continuous (fun z : ℝ => 2 * z * (q - C * z ^ 3)) by fun_prop) _ _) hi
    (fun z hz => mul_le_mul_of_nonneg_left (lower z hz) (by linarith only [hz.1] : 0 ≤ 2 * z))
  rw [fractional_kernel] at cmp
  have eq := congrArg (fun x : ℝ => x * w ^ 2) cut
  linarith

/-- Polynomial certificate for a fractional-moment lower bound with
uniformly bounded slope of the angular cumulative distribution. -/
theorem fractional_power {q C w J : ℝ} (hq : 0 ≤ q) (cut : C * w ^ 3 = q)
    (lower : 3 * q * w ^ 2 / 5 ≤ J) : q ^ 5 ≤ (5 * J / 3) ^ 3 * C ^ 2 := by
  have pow := pow_le_pow_left₀ (mul_nonneg hq (sq_nonneg w))
    (show q * w ^ 2 ≤ 5 * J / 3 by linarith) 3
  calc
    q ^ 5 = (q * w ^ 2) ^ 3 * C ^ 2 := by rw [← cut]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right pow (sq_nonneg _)

/-- First angular moment version of the same tail argument. -/
theorem first_tail (tail : ℝ → ℝ) {q C b m : ℝ} (hb : 0 ≤ b) (cut : C * b = q)
    (hi : IntervalIntegrable tail volume 0 b)
    (lower : ∀ z ∈ Icc (0 : ℝ) b, q - C * z ≤ tail z)
    (layer : (∫ z in (0 : ℝ)..b, tail z) ≤ m) : q * b / 2 ≤ m := by
  have cmp := intervalIntegral.integral_mono_on hb (Continuous.intervalIntegrable
    (show Continuous (fun z : ℝ => q - C * z) by fun_prop) _ _) hi lower
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id] at cmp
  simp only [sub_zero, zero_pow (by norm_num : 2 ≠ 0), smul_eq_mul] at cmp
  have eq := congrArg (fun x : ℝ => x * b) cut
  linarith

/-- A single named rational envelope suffices for all lower degrees.
It uses pi>3.1415926 and belt width 0.001. -/
def densityCap (degree : ℝ) : ℝ := (degree + 4) / (3.1415926 * 0.999999)

/-- Transfer the analytic bound to its conservative rational envelope. -/
theorem rational_cap {degree : ℝ} (hd : 0 ≤ degree) :
    (degree + 4) / (Real.pi * 0.999999) ≤ densityCap degree := by
  unfold densityCap
  have hπ : (3.1415926 : ℝ) ≤ Real.pi := by linarith only [Real.pi_gt_d20]
  exact div_le_div_of_nonneg_left (by linarith) (by norm_num)
    (mul_le_mul_of_nonneg_right hπ (by norm_num))

/-- The actual material fractional moment is too small for the complete
angular marginal to have degree at most 1,313,269. -/
theorem aggregate_certificate {J : ℝ} (hJ : 0 ≤ J) (gate : J < 0.00010732) :
    (5 * J / 3) ^ 3 * (densityCap 1313269) ^ 2 < 1 := by
  have p := pow_le_pow_left₀ (show 0 ≤ 5 * J / 3 by positivity)
    (show 5 * J / 3 ≤ 5 * 0.00010732 / 3 by linarith) 3
  exact (mul_le_mul_of_nonneg_right p (sq_nonneg _)).trans_lt (by norm_num [densityCap])

/-- Conditional angular mean at least m gives m²≤E[Vt]² E[V⁻²]
from Jensen and the energy-shell speed weighting. -/
theorem speed_budget {m v a b : ℝ} (hm : 0 ≤ m) (hv : 0 ≤ v) (ha : 0 ≤ a)
    (jensen : 1 ≤ v ^ 2 * a) (flux : m * v ≤ b) : m ^ 2 ≤ b ^ 2 * a := by
  have p := mul_le_mul_of_nonneg_left jensen (sq_nonneg m)
  have q := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hm hv) flux 2) ha
  nlinarith only [p, q]

/-- At any operating mean pressure the speed/inertia coefficient is
bounded by its value at the floor. -/
theorem operating_speed {p Q M : ℝ} (hp : 429000 ≤ p) (hQ : 0 ≤ Q) (cap : Q ≤ 600)
    (mass : M ≤ 0.197 + 6.07e-7 * p) :
    (4 * Q / (3 * p)) ^ 2 * (M / (3 * p)) ≤
      (2400 / (3 * 429000 : ℝ)) ^ 2 * ((0.197 + 6.07e-7 * 429000) / (3 * 429000)) := by
  have hden : 0 < 3 * p := by linarith
  have q : 4 * Q / (3 * p) ≤ (2400 / (3 * 429000 : ℝ)) := by
    apply (div_le_iff₀ hden).mpr
    linarith
  have m : M / (3 * p) ≤ (0.197 + 6.07e-7 * 429000) / (3 * 429000 : ℝ) := by
    apply (div_le_iff₀ hden).mpr
    linarith
  have sq := pow_le_pow_left₀ (div_nonneg (by linarith only [hQ]) hden.le) q 2
  exact (mul_le_mul_of_nonneg_left m (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_right sq (by norm_num))

/-- The minimum shell angular mean for degree at most 1,412,945 is
already above the maximum operating value. -/
theorem shell_certificate :
    (2400 / (3 * 429000 : ℝ)) ^ 2 * ((0.197 + 6.07e-7 * 429000) / (3 * 429000)) <
      (1 / (2 * densityCap 1412945)) ^ 2 := by norm_num [densityCap]

/-- Aggregate impossibility after the fractional tail integral. -/
theorem aggregate_reject {J w : ℝ} (nonneg : 0 ≤ J) (gate : J < 0.00010732)
    (cut : densityCap 1313269 * w ^ 3 = 1) (cost : 3 * w ^ 2 / 5 ≤ J) : False := by
  have h := fractional_power (q := 1) (by norm_num) cut (by simpa using cost)
  linarith only [h, aggregate_certificate nonneg gate]

/-- Contradiction between the shell mean angular cost and the speed budget. -/
theorem shell_reject {m p Q M : ℝ} (floor : 429000 ≤ p) (hq : 0 ≤ Q) (power : Q ≤ 600)
    (mass : M ≤ 0.197 + 6.07e-7 * p) (shell : 1 / (2 * densityCap 1412945) ≤ m)
    (budget : m ^ 2 ≤ (4 * Q / (3 * p)) ^ 2 * (M / (3 * p))) : False := by
  have lower := pow_le_pow_left₀ (by norm_num [densityCap] :
    0 ≤ 1 / (2 * densityCap 1412945)) shell 2
  exact (not_lt_of_ge (lower.trans (budget.trans (operating_speed floor hq power mass))))
    shell_certificate

/-- An energetic component of pressure weight w, speed ratio K/P≥s
and shell aperture at least m pays this one-way incidence by itself. -/
theorem energetic_component {w s m p Q : ℝ} (power : 3 * p * w * s * m ≤ 2 * Q)
    (cap : Q ≤ 600) : 3 * p * w * s * m ≤ 1200 := by linarith

/-- A ninety-percent, ultra-relativistic pressure cohort excludes shell
degree 449 billion even when other species consume zero wall power. -/
theorem fast_cohort_cost :
    (1200 : ℝ) < 3 * 429000 * 0.9 * (0.99 * 299792458) / (2 * densityCap 449000000000) := by
  norm_num [densityCap]

/-- On a compact geodesic flow, repeated time derivatives form a skew
chain under the real Liouville inner product. A finite-degree descent
that kills one higher derivative therefore kills the first derivative. -/
theorem grazing_skew_chain {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : ℕ → E) (skew : ∀ j, inner ℝ (v (j + 1)) (v (j + 1)) =
      -inner ℝ (v j) (v (j + 2))) (L : ℕ) (last : v (L + 1) = 0) : v 1 = 0 := by
  induction L with
  | zero => exact last
  | succ k ih =>
    apply ih
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [skew, show v (k + 2) = 0 from last, inner_zero_right, neg_zero]

end PlasmaLean.Design.AngularWallDegree
