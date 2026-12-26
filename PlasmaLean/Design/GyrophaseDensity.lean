/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.FermionWallPressure
public import PlasmaLean.Design.CollisionalWallRefill

/-! # Electron count and gross energy incidence at a magnetized wall

The phase-volume of a gyrophase-averaged nonrelativistic cost sublevel
is linear in the trial cost. The layer-cake argument below converts a
measured occupation ceiling into a quadratic count bound. The relativistic
estimate keeps only electrons below 10 keV. Wall averages use the same
positive probability measure for every displayed quantity.
-/

public section
namespace PlasmaLean.Design.GyrophaseDensity

open MeasureTheory Set

/-- A linear bound on the occupied sublevel volume yields the optimal cost
for a fixed count. This statement also applies directly to a wall average. -/
theorem linear_capacity_cost (tail : ℝ → ℝ) {n a cost : ℝ}
    (count : 0 ≤ n) (capacity : 0 < a)
    (ht : IntervalIntegrable tail volume 0 (n / a))
    (occupied : ∀ u ∈ Icc 0 (n / a), n - a * u ≤ tail u)
    (layer : (∫ u in (0 : ℝ)..(n / a), tail u) ≤ cost) :
    n ^ 2 / (2 * a) ≤ cost := by
  have cmp := intervalIntegral.integral_mono_on (div_nonneg count capacity.le)
    (f := fun u : ℝ => n - a * u)
    (Continuous.intervalIntegrable (by fun_prop) _ _) ht occupied
  have eval : (∫ u in (0 : ℝ)..(n / a), n - a * u) = n ^ 2 / (2 * a) := by
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    simp only [sub_zero, zero_pow (by decide : 2 ≠ 0), smul_eq_mul]
    field_simp
    ring
  exact eval ▸ cmp.trans layer

/-- The sharp nonrelativistic variational cost relative to the isotropic
filled Fermi ball at the same density. -/
theorem gyrophase_ratio {n g m : ℝ} (hg : 0 < g) (hm : 0 < m) :
    n ^ 2 / (2 * ((4/3) * Real.pi ^ 3 * g * m ^ 2)) =
      (8 / Real.pi ^ 2) * (3 * n ^ 2 / (64 * Real.pi * g * m ^ 2)) := by
  field_simp
  ring

/-- The radial relativistic correction on the low-energy population. -/
theorem low_energy_correction {γ : ℝ} (pos : 0 < γ) (cutoff : γ ≤ 52 / 51) :
    0.97 ≤ 2 / (γ * (γ + 1)) := by
  apply (le_div_iff₀ (mul_pos pos (by linarith))).mpr
  nlinarith [mul_nonneg (show 0 ≤ 52 / 51 - γ by linarith)
    (show 0 ≤ 52 / 51 + γ + 1 by linarith)]

/-- Above the cutoff every particle's trace exceeds 19800 eV. A raw
100 eV pressure thermometer bounds the high-energy number fraction. -/
theorem high_number_fraction {high n : ℝ} (hn : 0 ≤ n)
    (hot : 19800 * high ≤ 300 * n) : high ≤ 0.0152 * n := by linarith

/-- Lower bound for the nonrelativistic isotropic SI power at the nominal density. -/
theorem nominal_ball_floor {mass : ℝ} (hp : 0 < mass) (hm : mass ≤ 9.109384e-31) :
    592 < 3 * (1.505e22 : ℝ) ^ 2 /
      (64 * Real.pi * (2 / (6.62607015e-34 : ℝ) ^ 3) * mass ^ 2) := by
  apply (lt_div_iff₀ (by positivity)).mpr
  have mass2 := pow_le_pow_left₀ hp.le hm 2
  have prod := mul_le_mul Real.pi_lt_d6.le mass2 (sq_nonneg _) (by norm_num)
  nlinarith only [prod]

/-- Measured charged incidence bounds the count in every gyrotropic
electron component below the cutoff, allowing arbitrary other species. -/
theorem low_count_cap {k Q : ℝ}
    (lower : 0.97 * (8 / Real.pi ^ 2) * 592 * (k / 1.505e22) ^ 2 ≤ Q)
    (cap : Q ≤ 600) : k < 1.709e22 := by
  have hπ := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d6.le 2
  have coeff : (465.4 : ℝ) ≤ 0.97 * (8 / Real.pi ^ 2) * 592 := by
    field_simp [Real.pi_ne_zero]
    nlinarith only [hπ]
  have h := mul_le_mul_of_nonneg_right coeff (sq_nonneg (k / 1.505e22))
  by_contra! large
  have k2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1.709e22) large 2
  nlinarith only [h.trans (lower.trans cap), k2]

/-- A fully gyrotropic electron trace requires substantial unmeasured
pressure at the hot gate, even if density can increase without fueling. -/
theorem ash_needed {k high n measured ash : ℝ}
    (gyro : k + high = n) (highCap : high ≤ 0.0152 * n) (lowCap : k < 1.709e22)
    (neutralCold : measured ≤ 2 * 100 * 1.602176634e-19 * n)
    (balance : 636000 ≤ measured + ash) : 79900 < ash := by linarith

/-- When ash is small at least eleven percent of all electrons must be
outside every gyrotropic subpopulation, even after discarding the hot tail. -/
theorem non_gyrotropic_count {k high n remainder measured ash : ℝ}
    (split : n ≤ k + high + remainder)
    (highCap : high ≤ 0.0152 * n) (lowCap : k < 1.709e22)
    (neutralCold : measured ≤ 2 * 100 * 1.602176634e-19 * n)
    (balance : 636000 ≤ measured + ash) (ashCap : ash ≤ 10000) :
    0.11 * n < remainder := by linarith

/-- Integrating shells filled through |cos θ| ≤ (p₀/r)³ gives a log count
and a log power. At six logarithmic intervals the density cost is small. -/
theorem grazing_shell_ratio {qBall q : ℝ} (ball : qBall < 5064)
    (shape : q ≤ qBall * (1 + 6 * 6) / ((1 + 3 * 6) ^ 2 * 0.98)) :
    q < 530 := by
  norm_num at shape
  linarith

/-- Range of scalar wall pressures reached by the positive traces at this count. -/
theorem constructive_wall_room {p : ℝ} (wanted : p ≤ 1.4e6) :
    p < 2 * 4.4e22 * (100 * 1.602176634e-19) := by linarith

/-- A separate grazing shell has small gross incidence even when it
supplies almost all the wall-frame kinetic pressure. -/
theorem constructive_wall_power {cold ion shell p : ℝ}
    (hc : cold < 530) (hi : ion < 1) (hs : shell ≤ 1.5 * 299792458 * 1e-14 * p)
    (hp : p ≤ 1.4e6) : cold + ion + shell < 538 := by linarith

/-- Two alternating polynomial bounds for the fraction refreshed by optical
age t. Integrating the previous bound proves the next one at every t ≥ 0. -/
theorem refresh_polynomials {t : ℝ} (age : 0 ≤ t) :
    t - t ^ 2 / 2 ≤ 1 - Real.exp (-t) ∧
    1 - Real.exp (-t) ≤ t - t ^ 2 / 2 + t ^ 3 / 6 := by
  have lower (u : ℝ) (hu : 0 ≤ u) : u - u ^ 2 / 2 ≤ 1 - Real.exp (-u) := by
    have comp := intervalIntegral.integral_mono_on (μ := volume) hu
      (f := fun x : ℝ => 1 - x) (g := fun x : ℝ => Real.exp (-x))
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (fun x _ => by linarith only [Real.add_one_le_exp (-x)])
    rw [CollisionalWallRefill.survival_integral, intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, integral_id] at comp
    simpa [smul_eq_mul] using comp
  refine ⟨lower t age, ?_⟩
  have comp := intervalIntegral.integral_mono_on (μ := volume) age
    (f := fun x : ℝ => Real.exp (-x)) (g := fun x : ℝ => 1 - x + (1 / 2) * x ^ 2)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (fun x hx => by linarith only [lower x hx.1])
  rw [CollisionalWallRefill.survival_integral, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, integral_id,
      intervalIntegral.integral_const_mul, integral_pow] at comp
  simp only [sub_zero, smul_eq_mul, mul_one, zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 2 + 1 ≠ 0)] at comp
  linarith

/-- Keeping the unrefreshed launch defect strengthens the mean pressure
estimate for the nominal isotropic burning core at unit BGK rate. -/
theorem hot_pressure_curve {t b kinetic defect initial : ℝ} (age : t ∈ Icc 0 1.5)
    (heat : initial + 3020 * b ≤ kinetic)
    (burn : b ≤ 0.02 → 0.08745 * (1 - Real.exp (-(t / 10))) ≤ b)
    (gain : b ≤ 0.02 → defect ≤ initial - 90 + 6.96 * (1 - Real.exp (-t)) + 6.1 * b)
    (higher : 0.02 < b → 120.5 ≤ kinetic - defect) :
    90 + 19.35 * t + 0.4 * t ^ 2 ≤ kinetic - defect := by
  by_cases hb : b ≤ 0.02
  · have fres := (refresh_polynomials age.1).2
    have fuel := (refresh_polynomials (show 0 ≤ t / 10 by linarith [age.1])).1
    nlinarith only [heat, burn hb, gain hb, fres, fuel, age.1, sq_nonneg t,
      mul_nonneg (sq_nonneg t) (sub_nonneg.mpr age.2)]
  · have sq := pow_le_pow_left₀ age.1 age.2 2
    nlinarith only [higher (lt_of_not_ge hb), age.2, sq]

/-- The uniform 1.5 s clock has first and second moments 0.75 in SI units. -/
theorem hot_gate_mean {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (t p : X → ℝ) (ht : Integrable t μ) (ht2 : Integrable (fun x => t x ^ 2) μ)
    (hp : Integrable p μ) (clock : (∫ x, t x ∂μ) = 0.75)
    (clock2 : (∫ x, t x ^ 2 ∂μ) = 0.75)
    (hot : ∀ᵐ x ∂μ, (2 / 3) * 5e19 * 1.602176634e-16 *
      (90 + 19.35 * t x + 0.4 * t x ^ 2) ≤ p x) :
    559750 < ∫ x, p x ∂μ := by
  let C : ℝ := (2 / 3) * 5e19 * 1.602176634e-16
  have c := integrable_const (μ := μ) (90 : ℝ)
  have lin := ht.const_mul 19.35
  have quad := ht2.const_mul 0.4
  have base : Integrable (fun x => 90 + 19.35 * t x) μ := c.add lin
  have bound := integral_mono_ae ((base.add quad).const_mul C) hp hot
  change (∫ x, C * ((90 + 19.35 * t x) + 0.4 * t x ^ 2) ∂μ) ≤ _ at bound
  rw [integral_const_mul, integral_add base quad, integral_add c lin,
    integral_const, integral_const_mul, integral_const_mul, probReal_univ, one_smul,
    clock, clock2] at bound
  dsimp [C] at bound
  linarith

theorem gate_ash_needed {k high n measured ash : ℝ}
    (gyro : k + high = n) (highCap : high ≤ 0.0152 * n) (lowCap : k < 1.709e22)
    (neutralCold : measured ≤ 2 * 100 * 1.602176634e-19 * n)
    (balance : 559750 ≤ measured + ash) : 3670 < ash := by linarith

end PlasmaLean.Design.GyrophaseDensity
