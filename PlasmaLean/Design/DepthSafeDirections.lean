/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.GyrophaseDensity
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Normal momentum of symmetric particle pairs at every planar depth

The transverse variables a and b are absolute momentum components normal
to the wall and tangent to the wall perpendicular to the guide. The depth
d is multiplied by |qB|. The physical measure calculation uses the full
semiclassical density on momentum space.
-/

public section
namespace PlasmaLean.Design.DepthSafeDirections

/-- Ratio before multiplication by the common wall velocity and Jacobian.
The two signs of the tangential momentum carry equal weight. -/
noncomputable def normalSum (a b d : ℝ) :=
  Real.sqrt (a ^ 2 + 2 * d * b - d ^ 2) + Real.sqrt (a ^ 2 - 2 * d * b - d ^ 2)

/-- A single symmetric pair passes all section tests precisely on this
closed angular cone, away from the null set of exactly grazing wall momenta. -/
theorem all_depths_iff {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    (∀ d : ℝ, 0 ≤ d → normalSum a b d ≤ 2 * a) ↔ b ^ 2 ≤ 3 * a ^ 2 := by
  constructor
  · intro all
    by_contra! bad
    have neg : a ^ 2 - 2 * b * b - b ^ 2 ≤ 0 := by nlinarith [sq_nonneg a]
    have nonneg : 0 ≤ a ^ 2 + 2 * b * b - b ^ 2 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have atB := all b hb
    rw [normalSum, Real.sqrt_eq_zero_of_nonpos neg, add_zero] at atB
    have cmp := pow_le_pow_left₀ (Real.sqrt_nonneg _) atB 2
    rw [Real.sq_sqrt nonneg] at cmp
    nlinarith
  · intro cone d hd
    unfold normalSum
    by_cases lo : 0 ≤ a ^ 2 - 2 * d * b - d ^ 2
    · have hi : 0 ≤ a ^ 2 + 2 * d * b - d ^ 2 := by nlinarith [mul_nonneg hd hb]
      have x := Real.sq_sqrt hi
      have y := Real.sq_sqrt lo
      have diff := sq_nonneg
        (Real.sqrt (a ^ 2 + 2 * d * b - d ^ 2) - Real.sqrt (a ^ 2 - 2 * d * b - d ^ 2))
      nlinarith [sq_nonneg d, sq_nonneg (Real.sqrt (a ^ 2 + 2 * d * b - d ^ 2) +
        Real.sqrt (a ^ 2 - 2 * d * b - d ^ 2) - 2 * a)]
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge lo), add_zero]
      apply (Real.sqrt_le_iff).mpr
      exact ⟨by linarith, by nlinarith [sq_nonneg (d - b)]⟩

/-- Angular phase volume relative to the isotropic filled ball gives a
quadratic lower cost for the population in the cone. -/
theorem wedge_price {n g m L : ℝ} (hg : 0 < g) (hm : 0 < m) (hL : 0 < L) :
    n ^ 2 / (2 * ((16 / 3) * Real.pi * g * m ^ 2 * L)) =
    (2 / L) * (3 * n ^ 2 / (64 * Real.pi * g * m ^ 2)) := by
  field_simp
  ring

/-- An elementary enclosure for the secant integral at π/3. -/
theorem secant_log : 0 < Real.log (2 + Real.sqrt 3) ∧ Real.log (2 + Real.sqrt 3) < 1.32 := by
  have rt := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have a : (2 + Real.sqrt 3 : ℝ) ≤ 3.733 := by nlinarith [Real.sqrt_nonneg 3]
  refine ⟨Real.log_pos (by linarith [Real.sqrt_nonneg 3]), ?_⟩
  apply (Real.log_lt_iff_lt_exp (by positivity)).mpr
  have el := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.718)
    (show 2.718 ≤ Real.exp 1 by linarith only [Real.exp_one_gt_d9]) 33
  rw [← Real.exp_natCast_mul] at el
  norm_num at el
  by_contra! hn
  have h := pow_le_pow_left₀ (Real.exp_pos _).le (hn.trans a) 25
  rw [← Real.exp_natCast_mul] at h
  norm_num at h
  linarith

/-- Relativistic cost below 10 keV, the spin ceiling, and the 600 W/m²
operating budget limit the mean count in the single-pair cone. -/
theorem wedge_count {k q : ℝ} (cost : 0.97 * (2 / Real.log (2 + Real.sqrt 3)) *
    592 * (k / 1.505e22) ^ 2 ≤ q) (power : q ≤ 600) : k < 1.25e22 := by
  have h := secant_log
  have coeff : 870 ≤ 0.97 * (2 / Real.log (2 + Real.sqrt 3)) * 592 := by
    calc
      870 ≤ (0.97 * 2 * 592) / Real.log (2 + Real.sqrt 3) :=
        (le_div_iff₀ h.1).mpr (by linarith only [h.2])
      _ = _ := by ring
  have small := mul_le_mul_of_nonneg_right coeff (sq_nonneg (k / 1.505e22))
  by_contra! large
  have sq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1.25e22) large 2
  nlinarith only [small.trans (cost.trans power), sq]

/-- At the ash-free launch, more than 15% by count lie outside the cone. -/
theorem launch_count {n low high outside measured : ℝ}
    (split : n ≤ low + high + outside) (lowCap : low < 1.25e22) (highCap : high ≤ 0.0152 * n)
    (cold : measured ≤ 2 * 100 * 1.602176634e-19 * n) (core : 480652 ≤ measured) :
    0.15 * n < outside := by linarith

/-- At late pressure with a limited ash contribution, the required fraction
outside the cone exceeds 34%. Individual depth defects can compensate. -/
theorem late_count {n low high outside measured ash : ℝ}
    (split : n ≤ low + high + outside) (lowCap : low < 1.25e22) (highCap : high ≤ 0.0152 * n)
    (cold : measured ≤ 2 * 100 * 1.602176634e-19 * n)
    (core : 636000 ≤ measured + ash) (ashCap : ash ≤ 10000) : 0.34 * n < outside := by
  linarith

/-- For the Poisson extension of the semicircle, v is the positive imaginary
part of sqrt((b+i*y)^2 - (a^2+b^2)). The smoothed stress exceeds the
material value precisely when its positive root exceeds a+y. -/
theorem harmonic_excess {a b y v : ℝ} (ha : 0 < a) (hy : 0 < y) (hv : 0 ≤ v)
    (root : v ^ 4 - (a ^ 2 + y ^ 2) * v ^ 2 = b ^ 2 * y ^ 2) :
    a + y < v ↔ 2 * a * (a + y) ^ 2 < b ^ 2 * y := by
  have pos : 0 < v ^ 2 + 2 * a * y := by positivity
  have diff :
      (v ^ 2 - (a + y) ^ 2) * (v ^ 2 + 2 * a * y) =
        y * (b ^ 2 * y - 2 * a * (a + y) ^ 2) := by linarith [root]
  have vals : a + y < v ↔ (a + y) ^ 2 < v ^ 2 :=
    (pow_lt_pow_iff_left₀ (by positivity) hv (by decide : 2 ≠ 0)).symm
  rw [vals, ← sub_pos, ← mul_pos_iff_of_pos_right pos, diff,
    mul_pos_iff_of_pos_left hy, sub_pos]

/-- A smooth depth test separates a single pair at some scale exactly when
the squared tangential-to-normal ratio exceeds eight. The scale y=a works. -/
theorem exists_harmonic_scale {a b : ℝ} (ha : 0 < a) :
    (∃ y > 0, 2 * a * (a + y) ^ 2 < b ^ 2 * y) ↔ 8 * a ^ 2 < b ^ 2 := by
  constructor
  · rintro ⟨y, hy, h⟩
    by_contra! bound
    nlinarith only [h, mul_le_mul_of_nonneg_right bound hy.le,
      mul_nonneg ha.le (sq_nonneg (a - y))]
  · intro h
    exact ⟨a, ha, by nlinarith only [mul_lt_mul_of_pos_right h ha]⟩

end PlasmaLean.Design.DepthSafeDirections
