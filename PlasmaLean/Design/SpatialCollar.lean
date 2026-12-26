/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.SynchronizedBuffer
public import PlasmaLean.Design.ThermalWallMixtures

/-! # Area and time averages for a spatially varying exterior collision rate

The thermalized electron fraction bounds fusion events by permanently tagging
each incoming fuel nucleus at its first scattering. The estimates apply to a
probability measure on the material or on the material times the operating gate.
-/

public section
noncomputable section
namespace PlasmaLean.Design.SpatialCollar
open MeasureTheory Set

/-- The relativistic filled cold ball has an incoming radial flux extremely
close to its nonrelativistic expression, since its Fermi momentum is small. -/
theorem radial_floor {m h n γ flux : ℝ} (mass : 0 < m) (planck : 6.626e-34 ≤ h)
    (electrons : 1.505e22 ≤ n) (massCap : m ≤ 9.11e-31)
    (rel : γ ∈ Icc 1 1.000000001)
    (kinetic : 3 * n ^ 2 * h ^ 3 ≤ flux * (128 * Real.pi * m ^ 2 * (γ + 1) * γ / 2))
    (nonneg : 0 ≤ flux) : 592.2 < flux := by
  have hm := (sq_le_sq₀ mass.le (by norm_num : (0:ℝ) ≤ 9.11e-31)).mpr massCap
  have hn := (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1.505e22) (by linarith)).mpr electrons
  have hh : (6.626e-34 : ℝ) ^ 3 ≤ h ^ 3 := pow_le_pow_left₀ (by norm_num) planck 3
  have num := mul_le_mul hn hh (by positivity) (sq_nonneg _)
  have g := mul_le_mul (by linarith [rel.2] : γ + 1 ≤ 2.000000001)
    rel.2 (by linarith [rel.1]) (by norm_num)
  have den := mul_le_mul (mul_le_mul Real.pi_lt_d6.le hm (sq_nonneg _) (by norm_num))
    g (by nlinarith [rel.1]) (by norm_num)
  have d : 128 * Real.pi * m ^ 2 * (γ + 1) * γ / 2 ≤ 3.3375e-58 := by nlinarith only [den]
  linarith only [mul_le_mul_of_nonneg_left d nonneg, num, kinetic]

theorem surviving_electrons {η old full : ℝ} (rare : η ≤ 1e-4)
    (ball : 592.2 ≤ full) (oldCount : (1 - η) * full ≤ old) : 592 < old := by
  have := mul_le_mul_of_nonneg_left ball (by linarith : 0 ≤ 1 - η)
  linarith

/-- Averaging the surviving radial cold ball and refreshed electron gain
retains the pointwise affine lower bound. The 0.1 W/m² allowance is the
error between the frozen reference and the actual regular material trace. -/
theorem refresh_mean {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (fraction power : X → ℝ) (hf : Integrable fraction μ) (hp : Integrable power μ)
    (floor : ∀ᵐ x ∂μ, 591.9 + (7.8e11 - 592) * fraction x ≤ power x)
    (cap : (∫ x, power x ∂μ) ≤ 600) : (∫ x, fraction x ∂μ) < 1.04e-11 := by
  have c := integrable_const (μ := μ) (591.9 : ℝ)
  have f := hf.const_mul (7.8e11 - 592)
  have bound := integral_mono_ae (c.add f) hp floor
  simp only [Pi.add_apply, integral_add c f, integral_const, probReal_univ, one_smul,
    integral_const_mul] at bound
  linarith

/-- Each event uses a first-tagged parent. Repeated scattering of the
same tagged parent never creates an additional tagged particle. -/
theorem first_refresh_count {n survival dTag tTag burned : ℝ}
    (oldD : dTag ≤ (n / 2) * (1 - survival))
    (oldT : tTag ≤ (n / 2) * (1 - survival)) (uses : burned ≤ dTag + tTag) :
    burned ≤ n * (1 - survival) := by linarith

/-- Counts and the exact energy ledger give a uniform upper bound on the
energy of every refreshed alpha across even heavily scattering patches. -/
theorem ash_gain_cap {θ u : ℝ} (energy : 1.5 * (1.5 * 1.505e22) * θ ≤
    3 * 480652.9902 + (6.7e6 * 1.602176634e-19) * (1.505e22 / 2))
    (gain : u ≤ 3 * θ) : u < 4.48e6 * 1.602176634e-19 := by linarith

theorem ash_mean {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (fraction ash : X → ℝ) (hf : Integrable fraction μ) (hα : Integrable ash μ)
    (small : (∫ x, fraction x ∂μ) ≤ 1.04e-11)
    (events : ∀ᵐ x ∂μ, ash x ≤ ((2 / 3) * (6.7e6 * 1.602176634e-19) * 1.505e22) *
      fraction x) : (∫ x, ash x ∂μ) < 0.12 := by
  have bound := integral_mono_ae hα
    (hf.const_mul ((2 / 3) * (6.7e6 * 1.602176634e-19) * 1.505e22)) events
  rw [integral_const_mul] at bound
  linarith

/-- If an exposure envelope exceeds a global spatial oscillation budget
by one, every frozen location already has at least one collision unit. -/
theorem no_common_stop {S spread exposure fraction : ℝ} (stop : spread + 1 ≤ S)
    (modulation : S ≤ exposure + spread) (survival : fraction ≥ exposure / (1 + exposure)) :
    (1 / 2 : ℝ) ≤ fraction := by
  have he : 1 ≤ exposure := by linarith
  have h : (1/2 : ℝ) ≤ exposure / (1 + exposure) := by
    apply (le_div_iff₀ (by linarith)).mpr
    linarith
  linarith

/-- The hot-pressure lower curve, in keV of half trace per original pair,
applies also after the four-percent burn crossing. -/
theorem core_curve {b t U defect : ℝ} (age : t ∈ Icc 0 1.5)
    (energy : 90 + 3020 * b ≤ U) (half : 0 ≤ U - 2 * defect)
    (low : b ≤ 0.02 → 0.08745 * 0.1 * t / 1.15 ≤ b)
    (d₁ : b ≤ 0.02 → defect ≤ 7.1) (d₂ : b ≤ 0.04 → defect ≤ 16)
    (d₃ : b ≤ 0.05 → defect ≤ 32) : 82.9 + 22.9 * t ≤ U - defect := by
  by_cases h₁ : b ≤ 0.02
  · have slope : 22.9 * t ≤ 3020 * b := calc
      22.9 * t ≤ (3020 * (0.08745 * 0.1 / 1.15)) * t :=
        mul_le_mul_of_nonneg_right (by norm_num) age.1
      _ = 3020 * (0.08745 * 0.1 * t / 1.15) := by ring
      _ ≤ 3020 * b := mul_le_mul_of_nonneg_left (low h₁) (by norm_num)
    linarith only [energy, d₁ h₁, slope]
  by_cases h₂ : b ≤ 0.04
  · linarith [d₂ h₂, age.2]
  by_cases h₃ : b ≤ 0.05
  · linarith [d₃ h₃, age.2]
  linarith [age.2]

theorem core_gate_mean {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (t p : X → ℝ) (ht : Integrable t μ) (hp : Integrable p μ)
    (clock : (∫ x, t x ∂μ) = 0.75)
    (hot : ∀ᵐ x ∂μ, (2 / 3) * 5e19 * 1.602176634e-16 * (82.9 + 22.9 * t x) ≤ p x) :
    533000 < ∫ x, p x ∂μ := by
  let C : ℝ := (2 / 3) * 5e19 * 1.602176634e-16
  have c := integrable_const (μ := μ) (82.9 : ℝ)
  have hlin := ht.const_mul 22.9
  have bound := integral_mono_ae ((c.add hlin).const_mul C) hp hot
  simp only [Pi.add_apply, integral_const_mul, integral_add c hlin, integral_const,
    probReal_univ, one_smul, clock] at bound
  dsimp [C] at bound
  linarith

theorem mean_pressure_gap {hot measured ash exterior : ℝ} (core : 533000 < hot)
    (temperature : measured ≤ 483000) (rareAsh : ash ≤ 0.12)
    (comparison : exterior ≤ measured + ash + 1000) : 48000 < hot - exterior := by linarith

end PlasmaLean.Design.SpatialCollar
