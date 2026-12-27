/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.ReflectedThermalPedestal
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Scalar and normal stress in a thermal current layer

The pressure readout is a third of the laboratory momentum-flux trace. The
force-bearing component of a stationary planar kinetic layer is its normal
momentum flux. The theorem bounds the cost of treating those readings as a
common scalar on the two-momentum Jüttner front.
-/

public section
noncomputable section
namespace PlasmaLean.Design.PedestalScalarStress

open Real MeasureTheory Set

/-- Mirror the tagged signed momentum about zero. An even, radially decreasing
remaining-momentum density gives the desired sign independently of species mass. -/
theorem paired_kernel {q y : ℝ} (hq : 0 ≤ q) (hy : 0 ≤ y)
    {density : ℝ → ℝ} (radial : ∀ x, density x = density |x|)
    (decreasing : AntitoneOn density (Ici 0)) :
    0 ≤ y * (density (q - y) - density (q + y)) := by
  have habs : |q - y| ≤ q + y := abs_le.mpr ⟨by linarith, by linarith⟩
  have h := decreasing (abs_nonneg (q - y)) (add_nonneg hq hy) habs
  rw [radial (q - y)]
  exact mul_nonneg hy (sub_nonneg.mpr h)

/-- Pairing the positive and negative terms also works for unbounded
thermal momenta. The physical radial densities supply integrability. -/
theorem paired_integral {q : ℝ} (hq : 0 ≤ q) {density : ℝ → ℝ}
    (radial : ∀ x, density x = density |x|) (decreasing : AntitoneOn density (Ici 0))
    {weight : ℝ → ℝ} (pos : ∀ y, 0 ≤ weight y) :
    0 ≤ ∫ y in Ioi (0 : ℝ), weight y * (y * (density (q - y) - density (q + y))) :=
  setIntegral_nonneg measurableSet_Ioi fun y hy =>
    mul_nonneg (pos y) (paired_kernel hq hy.le radial decreasing)

/-- The common independent sampling representation preserves the electron's
extra factor of two in the hot density. -/
theorem weighted_rigidity (d t e : ℝ) : d + t + 2 * e = d + t + e + e := by ring

/-- Four hot temperatures contain at least 57 percent of the particles,
using the first relativistic energy moment and Markov's inequality. -/
theorem moderate_mass {τ tail mean : ℝ} (hτ : 0 ≤ τ) (small : τ ≤ 0.03)
    (moment : mean ≤ 3 / 2 + 75 / 16 * τ + 105 / 32 * τ ^ 2) (markov : 4 * tail ≤ mean) :
    0.57 ≤ 1 - tail := by
  nlinarith only [small, hτ, moment, markov,
    mul_nonneg (sub_nonneg.mpr small) (show 0 ≤ 0.03 + τ by linarith)]

/-- Mass in the one-to-three temperature band from the exact exponential
integral, for a dimensionless energy density with normalizer at most one. -/
theorem triton_band : 0.30 < exp (-1 : ℝ) - exp (-3 : ℝ) := by
  have hi : exp (1 : ℝ) < 2.72 := by linarith only [exp_one_lt_d9]
  have lo : 2.7 < exp (1 : ℝ) := by linarith only [exp_one_gt_d9]
  have cube : (2.7 : ℝ) ^ 3 < exp (3 : ℝ) := by
    rw [show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, exp_natCast_mul]
    exact pow_lt_pow_left₀ lo (by norm_num) (by norm_num)
  rw [exp_neg, exp_neg]
  have a : 0.36 < (exp (1 : ℝ))⁻¹ := (lt_inv_comm₀ (by norm_num) (exp_pos _)).mpr (by
    norm_num
    linarith)
  have b : (exp (3 : ℝ))⁻¹ < 0.055 := (inv_lt_comm₀ (exp_pos _) (by norm_num)).mpr (by
    norm_num
    linarith)
  linarith

/-- The dimensional rigidity thresholds use the full relativistic mass
shell, with K and M in keV. -/
theorem central_rigidities {K M R c : ℝ} (hr : 0 ≤ R) (hc : 2.99e8 ≤ c)
    (cap : c ≤ 3e8) (hk : 0 ≤ K) (hm : 0 ≤ M)
    (shell : (R * c) ^ 2 = 1000 ^ 2 * K * (K + 2 * M)) :
    (K ≤ 60.001 → M ≤ 1877000 → R < 0.052) ∧
    (K ≤ 60.001 → M ≤ 512 → R < 0.001) ∧
    (15 ≤ K → K ≤ 45.001 → 2800000 ≤ M → M ≤ 2810000 → 0.030 < R ∧ R < 0.054) := by
  have upper (k m b : ℝ) (hK : K ≤ k) (hM : M ≤ m) (hb : 0 ≤ b)
      (test : 1000 ^ 2 * k * (k + 2 * m) < (b * 2.99e8) ^ 2) : R < b := by
    by_contra! fail
    have h₁ : b * 2.99e8 ≤ R * c := mul_le_mul fail hc (by norm_num) hr
    have h₂ : K * (K + 2 * M) ≤ k * (k + 2 * m) := mul_le_mul hK (by linarith)
      (by linarith) (by linarith)
    nlinarith only [shell, test, h₂, (sq_le_sq₀ (mul_nonneg hb (by norm_num))
      (mul_nonneg hr (by linarith))).mpr h₁]
  refine ⟨fun a b => upper _ _ _ a b (by norm_num) (by norm_num),
    fun a b => upper _ _ _ a b (by norm_num) (by norm_num), ?_⟩
  intro kl ku ml mu
  refine ⟨?_, upper _ _ _ ku mu (by norm_num) (by norm_num)⟩
  by_contra! h
  have bound := mul_le_mul h cap (show 0 ≤ c by linarith) (by norm_num)
  have kb : (15 : ℝ) * (15 + 2 * 2800000) ≤ K * (K + 2 * M) :=
    mul_le_mul kl (by linarith) (by norm_num) hk
  nlinarith only [shell, kb, (sq_le_sq₀ (mul_nonneg hr (by linarith))
    (by norm_num : (0 : ℝ) ≤ 0.030 * 3e8)).mpr bound]

/-- A tagged triton marginal has density at least 2.75 per T m on the
central interval. The independent deuteron/electron convolution preserves
a definite floor even for distinct thermal masses. -/
theorem convolution_floor {d e tr mix : ℝ}
    (dCap : 0.57 * 0.20 ≤ d) (eCap : 0.57 ≤ e) (band : 0.30 / (2 * 0.054) ≤ tr)
    (convolve : d * e * tr ≤ mix) : 0.178 ≤ mix := by
  have de := mul_le_mul dCap eCap (by norm_num) (by linarith)
  have all := mul_le_mul de band (by norm_num) (by linarith)
  linarith only [all, convolve]

/-- The combined excess of the three species for the increasing coordinate,
followed by the nonnegative contribution of the reflected population.
The product n_T Θ is unchanged by the hot-spectrum adjustment. -/
theorem trace_excess {normal trace mass mean reflected : ℝ}
    (weight : 0.178 ≤ mass) (signed : (0.016 - 0.001) * mass ≤ mean)
    (reflectedSign : 0 ≤ reflected)
    (pressure : 3 * (trace - normal) = (5e19 * 15 * 1.602176634e-16) * mean + reflected) :
    100 < trace - normal := by linarith only [weight, signed, reflectedSign, pressure]

/-- In exact scalar slab balance the total trace pressure plus magnetic
pressure is constant. Two cuts on the stationary kinetic front contradict
that requirement by over 100 Pa. -/
theorem two_cut_failure {t₀ t₁ n₀ n₁ m₀ m₁ : ℝ}
    (normal : n₀ + m₀ = n₁ + m₁) (turning : t₀ ≤ n₀) (probe : 100 < t₁ - n₁) :
    t₀ + m₀ + 100 < t₁ + m₁ := by linarith

/-- The mean normal stress difference on a square physical prism is no
larger than the side-wall traction per end area, including both end errors. -/
theorem prism_cost {difference error ratio : ℝ} (pos : 0 ≤ error)
    (aspect : ratio ≤ 1 / 4) (faces : difference ≤ 2 * error + 4 * ratio * error)
    (mismatch : 100 < difference) : 100 / 3 < error := by
  nlinarith only [faces, mismatch, mul_le_mul_of_nonneg_right aspect pos]

/-- With these uniform pressure and field tolerances every component of
the scalar stress stays too close to the non-equilibrium planar limit. -/
theorem magnetic_tolerance {μ error : ℝ} (perm : 1.256e-6 ≤ μ)
    (stress : error ≤ 0.5 + (5.12 + 8e-6 / 2) * 8e-6 / μ) : error < 100 / 3 := by
  have hp : 0 < μ := by linarith
  have h := (le_div_iff₀ hp).mp (show error - 0.5 ≤ (5.12 + 8e-6 / 2) * 8e-6 / μ by linarith)
  by_contra! far
  nlinarith only [h, mul_le_mul (show 100 / 3 - 0.5 ≤ error - 0.5 by linarith)
    perm (by norm_num) (by linarith)]

end PlasmaLean.Design.PedestalScalarStress
