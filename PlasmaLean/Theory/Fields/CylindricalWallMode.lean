/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic

/-!
# Attenuation of the first angular harmonic inside a cylindrical vacuum wall

The modified Bessel derivative I₁'(r) has the positive Maclaurin series used
below. Its second term alone gives a quantitative separation between two radii.
In a longitudinal mode with wavenumber k the argument is k times physical
radius. This supplies a nonzero first-order normal field on a parallel surface
and the distinct Fourier coefficient required on a field-following surface.
-/

public section
noncomputable section
namespace PlasmaLean.Fields.CylindricalWallMode

/-- Term of the power series for I₁', grouped against a convergent exponential series. -/
@[expose] def slopeTerm (r : ℝ) (j : ℕ) : ℝ :=
  ((2 * j + 1 : ℝ) / (2 * (j + 1) * j.factorial)) *
    ((r ^ 2 / 4) ^ j / j.factorial)

/-- Radial response, in the dimensionless argument of the Bessel function. -/
def radialSlope (r : ℝ) : ℝ := ∑' j, slopeTerm r j

/-- The differentiated series converges for every real radial argument. -/
theorem slopeTerm_summable (r : ℝ) : Summable (slopeTerm r) := by
  apply Summable.of_nonneg_of_le (fun _ => by unfold slopeTerm; positivity) _
    (Real.summable_pow_div_factorial (r ^ 2 / 4))
  intro j
  have hj : (1 : ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hden : (2 * j + 1 : ℝ) / (2 * (j + 1) * j.factorial) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [mul_le_mul_of_nonneg_left hj (show 0 ≤ 2 * ((j : ℝ) + 1) by positivity)]
  exact mul_le_of_le_one_left (by positivity) hden

/-- The quadratic term alone detects the change in radial slope. All remaining
terms increase with r for r≥0. This gives a strict margin for every positive
inward offset, even when the offset is small. -/
theorem radial_slope_gap {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    3 / 16 * (y ^ 2 - x ^ 2) ≤ radialSlope y - radialSlope x := by
  have hs (j : ℕ) : 0 ≤ slopeTerm y j - slopeTerm x j := by
    apply sub_nonneg.mpr
    unfold slopeTerm
    gcongr
  have term := ((slopeTerm_summable y).sub (slopeTerm_summable x)).le_tsum 1 (fun j _ => hs j)
  rw [Summable.tsum_sub (slopeTerm_summable y) (slopeTerm_summable x)] at term
  change slopeTerm y 1 - slopeTerm x 1 ≤ radialSlope y - radialSlope x at term
  have first (z : ℝ) : slopeTerm z 1 = 3 / 16 * z ^ 2 := by norm_num [slopeTerm]; ring
  rw [first, first] at term
  linarith only [term]

/-- Any nonzero first-angular-mode displacement must be attenuated to cancel its
first-order normal field inside. The formula applies to sine and cosine amplitudes. -/
theorem fitted_amplitude {inner outer amplitude base coeff : ℝ} (hin : 0 ≤ inner)
    (hsep : inner < outer) (hc : coeff ≠ 0) (hbase : base ≠ 0)
    (wall : base * amplitude = coeff * radialSlope outer) :
    coeff * radialSlope inner - base * amplitude ≠ 0 ∧
    (∃! corrected : ℝ, coeff * radialSlope inner - base * corrected = 0) := by
  have hgap := radial_slope_gap hin hsep.le
  have hpos := mul_pos (sub_pos.mpr hsep) (add_pos_of_pos_of_nonneg (hin.trans_lt hsep) hin)
  constructor
  · intro hzero
    rw [wall, ← mul_sub] at hzero
    have h := (mul_eq_zero.mp hzero).resolve_left hc
    linarith only [hgap, hpos, h]
  · refine ⟨coeff * radialSlope inner / base, ?_, ?_⟩
    · field_simp
      ring
    · intro other h
      apply (eq_div_iff hbase).2
      linarith only [h]

end PlasmaLean.Fields.CylindricalWallMode
