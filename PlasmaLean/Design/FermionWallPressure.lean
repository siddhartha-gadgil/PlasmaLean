/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic

/-!
# Occupation, normal stress and half-space kinetic power

The occupation ceiling is a hypothesis on a positive semiclassical momentum
density. The frequency of wall contacts is weighted with the normal velocity.
Unrelated electromagnetic stress does not enter the kinetic pressure input.
-/

public section
namespace PlasmaLean.Design.FermionWallPressure

open MeasureTheory Set

/-- A filled sublevel gives the variational lower bound for ANY measurable
occupied spectrum under the given cap, including anisotropic spectra. -/
theorem occupation_dual {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f A B : X → ℝ) {g u : ℝ}
    (hf : ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ g)
    (hA : Integrable (fun x => A x * f x) μ) (hB : Integrable (fun x => B x * f x) μ)
    (hD : Integrable (fun x => max (u * B x - A x) 0) μ) :
    u * (∫ x, B x * f x ∂μ) - g * (∫ x, max (u * B x - A x) 0 ∂μ) ≤
      ∫ x, A x * f x ∂μ := by
  have hp : ∀ᵐ x ∂μ, u * (B x * f x) - A x * f x ≤ g * max (u * B x - A x) 0 :=
    hf.mono fun x hx => by
      rw [show u * (B x * f x) - A x * f x = (u * B x - A x) * f x by ring, mul_comm g]
      by_cases h : 0 ≤ u * B x - A x
      · simpa [max_eq_left h] using mul_le_mul_of_nonneg_left hx.2 h
      · simp only [max_eq_right (le_of_not_ge h), zero_mul]
        exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hx.1
  have hi := integral_mono_ae ((hB.const_mul u).sub hA) (hD.const_mul g) hp
  simp only [Pi.sub_apply] at hi
  rw [integral_sub (hB.const_mul u) hA, integral_const_mul, integral_const_mul] at hi
  linarith

/-- The dimensionless cross-section integral in the exact relativistic dual. -/
theorem dual_polynomial_integral :
    (∫ s : ℝ in 0..1, s ^ 3 * (1 - s) ^ 2) = 1 / 60 := by
  let F (x : ℝ) := x ^ 4 / 4 - 2 * x ^ 5 / 5 + x ^ 6 / 6
  have hd (x : ℝ) : HasDerivAt F (x ^ 3 * (1 - x) ^ 2) x := by
    dsimp [F]
    convert ((((hasDerivAt_pow 4 x).div_const 4).sub
      (((hasDerivAt_pow 5 x).const_mul 2).div_const 5)).add
      ((hasDerivAt_pow 6 x).div_const 6)) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun x _ => hd x)
    ((show Continuous (fun s : ℝ => s ^ 3 * (1 - s) ^ 2) by fun_prop).intervalIntegrable 0 1)]
  norm_num [F]

/-- A relativistic Jacobian upper bound at every tested electron trial speed. -/
theorem jacobian_upper {z : ℝ} (hz : 0 ≤ z) (hmax : z ≤ 0.0003) :
    (1 + z ^ 2) / (1 - z ^ 2) ^ 5 ≤ 1.000001 := by
  have hs : z ^ 2 ≤ 0.0003 ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hmax)
      (add_nonneg (by norm_num : (0 : ℝ) ≤ 0.0003) hz)]
  have hbase : 1 - (0.0003 : ℝ) ^ 2 ≤ 1 - z ^ 2 := by linarith
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 - 0.0003 ^ 2) hbase 5
  apply (div_le_iff₀ (pow_pos (by linarith : 0 < 1 - z ^ 2) 5)).mpr
  linarith

/-- The relativistic penalty integral is bounded on the whole velocity trial,
with no velocity assumption on the actual electron distribution. -/
theorem dual_integral_bound {β : ℝ} (hb : 0 ≤ β) (hmax : β ≤ 0.0003) :
    (∫ s : ℝ in 0..1, s ^ 3 * (1 - s) ^ 2 *
      ((1 + (β * s) ^ 2) / (1 - (β * s) ^ 2) ^ 5)) ≤ 1.000001 / 60 := by
  have hz (s : ℝ) (hs : s ∈ Icc 0 1) : 0 ≤ β * s ∧ β * s ≤ 0.0003 :=
    ⟨mul_nonneg hb hs.1, (mul_le_of_le_one_right hb hs.2).trans hmax⟩
  have hc : ContinuousOn (fun s : ℝ => s ^ 3 * (1 - s) ^ 2 *
      ((1 + (β * s) ^ 2) / (1 - (β * s) ^ 2) ^ 5)) (Icc 0 1) := by
    apply ContinuousOn.mul (by fun_prop)
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro s hs
    apply pow_ne_zero
    have ht := hz s hs
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2)
      (add_nonneg (by norm_num : (0 : ℝ) ≤ 0.0003) ht.1)]
  have hi := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    ((uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1) ▸ hc).intervalIntegrable)
    ((show Continuous (fun s : ℝ => 1.000001 * (s ^ 3 * (1 - s) ^ 2)) by
      fun_prop).intervalIntegrable 0 1) (fun s hs => by
        have ht := hz s hs
        rw [mul_comm 1.000001]
        exact mul_le_mul_of_nonneg_left (jacobian_upper ht.1 ht.2)
          (mul_nonneg (pow_nonneg hs.1 _) (sq_nonneg _)))
  rw [intervalIntegral.integral_const_mul, dual_polynomial_integral] at hi
  linarith

/-- Exact SI spin-two occupation ceiling with momentum relative to d³p. -/
noncomputable def spinCap : ℝ := 2 / (6.62607015e-34) ^ 3

/-- A certified upper envelope for the filled relativistic sublevel. -/
noncomputable def electronPenalty (u : ℝ) : ℝ :=
  (4 * 3.141593 / 15) * spinCap * (9.109384e-31) ^ 4 * u ^ 6 * 1.000001

/-- Compose the physical one-dimensional dual with the certified SI envelope. -/
theorem relativistic_dual_to_SI {P I u m β : ℝ}
    (hm : 0 ≤ m) (hmmax : m ≤ 9.109384e-31) (hb : 0 ≤ β) (hmax : β ≤ 0.0003)
    (dual : u * P / 2 - 16 * Real.pi * spinCap * m ^ 4 * u ^ 6 *
      (∫ s : ℝ in 0..1, s ^ 3 * (1 - s) ^ 2 *
        ((1 + (β * s) ^ 2) / (1 - (β * s) ^ 2) ^ 5)) ≤ I) :
    u * P / 2 - electronPenalty u ≤ I := by
  have hg : 0 ≤ spinCap := by norm_num [spinCap]
  have hcoeff : 0 ≤ 16 * Real.pi * spinCap * m ^ 4 * u ^ 6 := by positivity
  have ha := mul_le_mul_of_nonneg_left (dual_integral_bound hb hmax) hcoeff
  have hπ := Real.pi_lt_d6.le
  have h : 16 * Real.pi * spinCap * m ^ 4 * u ^ 6 * (1.000001 / 60) ≤ electronPenalty u := by
    unfold electronPenalty
    calc
      _ = (4 * Real.pi / 15) * spinCap * m ^ 4 * u ^ 6 * 1.000001 := by ring
      _ ≤ _ := by gcongr
  linarith only [ha, h, dual]

/-- Numerical lower incident powers for arbitrary angular distributions at
the two supplied lower bounds on electron normal pressure. -/
theorem electron_power_floors {P I : ℝ}
    (test : ∀ u ∈ Icc (0 : ℝ) 87228, u * P / 2 - electronPenalty u ≤ I) :
    (215000 ≤ P → 7.6420e9 < I) ∧ (240326.4951 ≤ P → 8.7346e9 < I) := by
  constructor
  · intro hp
    have h := test 85307 (by constructor <;> norm_num)
    norm_num [electronPenalty, spinCap] at h
    linarith
  · intro hp
    have h := test 87228 (by constructor <;> norm_num)
    norm_num [electronPenalty, spinCap] at h
    linarith

/-- A supporting line for x³ as a function of x², integrated with positive
relativistic inertial mass measure. It covers all species together. -/
theorem speed_moment_support {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (v : X → ℝ) {P I u : ℝ} (hu : 0 ≤ u) (hv : ∀ᵐ x ∂μ, 0 ≤ v x)
    (h₂ : Integrable (fun x => v x ^ 2) μ) (h₃ : Integrable (fun x => v x ^ 3) μ)
    (press : (∫ x, v x ^ 2 ∂μ) = P) (power : (∫ x, v x ^ 3 ∂μ) ≤ 4 * I) :
    3 * u * P - u ^ 3 * μ.real univ ≤ 8 * I := by
  have point : ∀ᵐ x ∂μ, (3 * u) * v x ^ 2 ≤ 2 * v x ^ 3 + u ^ 3 := hv.mono fun x hx => by
    nlinarith only [mul_nonneg (sq_nonneg (v x - u)) (show 0 ≤ 2 * v x + u by linarith)]
  have hi := integral_mono_ae (h₂.const_mul (3 * u))
    ((h₃.const_mul 2).add (integrable_const (u ^ 3))) point
  simp only [Pi.add_apply] at hi
  rw [integral_add (h₃.const_mul 2) (integrable_const (u ^ 3)), integral_const_mul,
    integral_const_mul, integral_const, smul_eq_mul, press] at hi
  linarith

/-- Eliminate the trial speed in the preceding estimate. -/
theorem pressure_cubic {P I M : ℝ} (hp : 0 ≤ P) (hi : 0 ≤ I) (hm : 0 < M)
    (support : ∀ u : ℝ, 0 ≤ u → 3 * u * P - u ^ 3 * M ≤ 8 * I) :
    P ^ 3 ≤ 16 * I ^ 2 * M := by
  let u := Real.sqrt (P / M)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hsq : u ^ 2 * M = P := by
    rw [show u ^ 2 = P / M from Real.sq_sqrt (div_nonneg hp hm.le)]
    field_simp
  have ht := support u hu
  have hlin : u * P ≤ 4 * I := by nlinarith only [ht, congrArg (u * ·) hsq]
  have h2 : (u * P) ^ 2 ≤ (4 * I) ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hlin)
      (add_nonneg (mul_nonneg hu hp) (show 0 ≤ 4 * I by positivity))]
  nlinarith only [mul_le_mul_of_nonneg_right h2 hm.le, congrArg (P ^ 2 * ·) hsq]

/-- The radial positive-part integral in the electron number bound. -/
theorem density_polynomial_integral (b : ℝ) :
    (∫ x in (0 : ℝ)..b, x ^ 2 * (b ^ 2 - x ^ 2)) = 2 * b ^ 5 / 15 := by
  let F (x : ℝ) := b ^ 2 * x ^ 3 / 3 - x ^ 5 / 5
  have hd (x : ℝ) : HasDerivAt F (x ^ 2 * (b ^ 2 - x ^ 2)) x := by
    dsimp [F]
    convert ((((hasDerivAt_pow 3 x).const_mul (b ^ 2)).div_const 3).sub
      ((hasDerivAt_pow 5 x).div_const 5)) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun x _ => hd x)
    ((show Continuous (fun x : ℝ => x ^ 2 * (b ^ 2 - x ^ 2)) by
      fun_prop).intervalIntegrable 0 b)]
  dsimp [F]
  ring

/-- Number-density certification from the radial occupation/pressure dual,
using 165 km/s for the trial momentum divided by the electron mass. -/
theorem electron_density_ceiling {n p : ℝ} (hp : p ≤ 481000)
    (bound : n ≤ 3 * 1.000001 * p / (9.109e-31 * 165000 ^ 2) +
      (8 * (22 / 7) / 15) * spinCap * (9.11e-31 * 165000) ^ 3) :
    n < 9.75e25 := by
  norm_num [spinCap] at bound
  linarith

/-- Compose the physical radial inequality at `b / m = 165000` with the
rounded SI certificate. The scalar input includes tangential particle stress. -/
theorem electron_density_from_radial_bound {n p m γ : ℝ} (hp : 0 ≤ p) (hpmax : p ≤ 481000)
    (hm : 9.109e-31 ≤ m) (hmmax : m ≤ 9.11e-31) (hγ : γ ≤ 1.000001)
    (radial : n ≤ 3 * γ * p / (m * 165000 ^ 2) +
      (8 * Real.pi / 15) * spinCap * (m * 165000) ^ 3) : n < 9.75e25 := by
  apply electron_density_ceiling hpmax
  apply radial.trans
  have hmpos : 0 ≤ m := by linarith
  have hg : 0 ≤ spinCap := by norm_num [spinCap]
  have hπ : Real.pi ≤ 22 / 7 := by linarith only [Real.pi_lt_d6]
  apply add_le_add
  · calc
      _ ≤ 3 * 1.000001 * p / (m * 165000 ^ 2) := by gcongr
      _ ≤ _ := by gcongr
  · gcongr

/-- Local neutrality and the trace bound limit the full relativistic inertial
mass density for D/T/e/fully stripped helium, without prescribing densities. -/
theorem mixture_inertia {n M : ℝ} (hn : n ≤ 9.75e25)
    (bound : M ≤ 5.011e-27 * n + 3 * 481000 / 299792458 ^ 2) : M < 0.489 := by
  linarith

theorem deuterium_inertia {n M : ℝ} (hn : n ≤ 9.75e25)
    (bound : M ≤ 3.345e-27 * n + 3 * 481000 / 299792458 ^ 2) : M < 0.327 := by
  linarith

/-- Watt per square metre floors independent of the electron pressure share. -/
theorem mixture_power_floors {P M I : ℝ} (hp : 430000 ≤ P)
    (support : ∀ u : ℝ, 0 ≤ u → 3 * u * P - u ^ 3 * M ≤ 8 * I) :
    (M ≤ 0.489 → 100e6 < I) ∧ (M ≤ 0.327 → 123e6 < I) := by
  constructor
  · intro hm
    linarith only [hp, hm, support 940 (by norm_num)]
  · intro hm
    linarith only [hp, hm, support 1150 (by norm_num)]

end PlasmaLean.Design.FermionWallPressure
