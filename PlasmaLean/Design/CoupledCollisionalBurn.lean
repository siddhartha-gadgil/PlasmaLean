/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CollisionalThermalBurn
import Mathlib.Tactic

/-! # A closed common-temperature BGK surrogate for a reacting charged mixture

Moments use keV per initial D–T pair unless otherwise specified. The common
rate collision conserves charged kinetic energy. D–T reactions exchange
energy with the emerging neutron. Isotropic thermal moments and the binary
reaction kinematics enter through their expressly stated identities.
-/

public section
namespace PlasmaLean.Design.CoupledCollisionalBurn

open Set

/-- Given the certified pair response under the two independent Jüttner
mixtures, clipping loses at most the cap times the missing product mass. -/
theorem envelope_rate {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    [MeasureTheory.IsProbabilityMeasure μ] (k w : X → ℝ) {b : ℝ}
    (hk : MeasureTheory.Integrable k μ) (hw : MeasureTheory.Integrable w μ)
    (hkw : MeasureTheory.Integrable (fun x => k x * w x) μ)
    (hcap : ∀ᵐ x ∂μ, k x ≤ 10) (hs : ∀ᵐ x ∂μ, w x ≤ 1)
    (hm : ∫ x, w x ∂μ = (1 - b) ^ 2) (hcert : 1.749 ≤ ∫ x, k x ∂μ) :
    1.749 - 20 * b ≤ ∫ x, k x * w x ∂μ := by
  have h := CollisionalThermalBurn.clipped_rate μ k w hk hw hkw hcap hs
  rw [hm] at h
  nlinarith only [hcert, h, sq_nonneg b]

/-- The uniform clipped rate forces a four-percent crossing by 6.2 s.
The rate is needed only up to that first crossing. -/
theorem four_percent_before (b db : ℝ → ℝ) (hb : b 0 = 0)
    (hc : ContinuousOn b (Icc 0 6.2)) (hd : ∀ t ∈ Ioo 0 6.2, HasDerivAt b (db t) t)
    (hr : ∀ t ∈ Ioo 0 6.2, b t ≤ 0.04 → 0.005 * (1.749 - 20 * b t) ≤ db t) :
    ∃ t ∈ Icc 0 6.2, 0.04 < b t := by
  by_contra! no
  have compare := Stability.TiltedWallPulse.energy_comparison (F := fun t => 0.08745 - b t)
    (dF := fun t => -db t) (k := -0.1) (continuousOn_const.sub hc)
    (fun t ht => (hd t ht).const_sub 0.08745)
    (fun t ht => by linarith only [hr t ht (no t ⟨ht.1.le, ht.2.le⟩)])
    (t := 6.2) (by constructor <;> norm_num)
  norm_num [hb, Real.exp_neg] at compare
  have e := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.62) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at e
  have endpoint := no 6.2 (by constructor <;> norm_num)
  have low : (0.04745 : ℝ) ≤ 0.08745 * (Real.exp 0.62)⁻¹ := by linarith only [compare, endpoint]
  rw [← div_eq_mul_inv] at low
  linarith only [(le_div_iff₀ (Real.exp_pos _)).mp low, e]

/-- The four-species common-rate BGK collision term vanishes in total energy
when its common temperature matches the total charged kinetic energy. -/
theorem collision_energy {ν d t e a D T E A : ℝ} (matched : d + t + e + a = D + T + E + A) :
    ν * (d - D) + ν * (t - T) + ν * (e - E) + ν * (a - A) = 0 := by
  linear_combination ν * matched

/-- The Maxwell–Jüttner integration-by-parts comparison controls the
difference between kinetic energy and half the pressure trace. -/
theorem juttner_defect {m θ u : ℝ} (hd : 0 < 8 * m - 6 * θ)
    (h : 4 * m * (u - 1.5 * θ) ≤ 3 * θ * (u + θ)) :
    u - 1.5 * θ ≤ 15 * θ ^ 2 / (8 * m - 6 * θ) := by
  apply (le_div_iff₀ hd).mpr
  linarith only [h]

/-- Ratios for two rest-mass and temperature bounds can be checked once
with a scalar polynomial, even if the matched temperature varies in time. -/
theorem defect_at_ceiling {m m₀ θ θ₁ d cap : ℝ} (hm : m₀ ≤ m) (ht : 0 ≤ θ)
    (hT : θ ≤ θ₁) (hd : 0 ≤ d) (hpos : 0 < 8 * m₀ - 6 * θ₁)
    (hmoment : (8 * m - 6 * θ) * d ≤ 15 * θ ^ 2)
    (hcap : 15 * θ₁ ^ 2 ≤ cap * (8 * m₀ - 6 * θ₁)) : d ≤ cap := by
  have h₁ := mul_le_mul_of_nonneg_right (show 8 * m₀ - 6 * θ₁ ≤ 8 * m - 6 * θ by linarith) hd
  have h₂ := pow_le_pow_left₀ ht hT 2
  exact (le_of_mul_le_mul_right (show d * (8 * m₀ - 6 * θ₁) ≤ cap * (8 * m₀ - 6 * θ₁) by
    linarith only [h₁, hmoment, h₂, hcap]) hpos)

/-- The populations at the original temperature need no additional charged
energy when a pair of fuel ions is replaced by one alpha. Monotonicity of
the matched energy then bounds the actual target temperature below. -/
theorem target_temperature_floor (energy : ℝ → ℝ) {θ initial gain b : ℝ}
    (hm : StrictMono energy) (hb : 0 ≤ b) (hg : 0 ≤ gain)
    (hreact : initial + gain * b ≤ energy θ) (hbase : energy 15 ≤ initial) : 15 ≤ θ := by
  apply hm.le_iff_le.mp
  linarith only [hbase, hreact, mul_nonneg hg hb]

/-- A mass-shell lower bound on equilibrium energy turns the measured
upper reaction yield into a common-temperature ceiling up to 4% burn. -/
theorem target_temperature_cap {b θ U gain cap : ℝ} (hb : b ≤ 0.04)
    (hθ : 0 ≤ θ) (hg : 0 ≤ gain) (ht : 1.5 * (4 - b) * θ ≤ U)
    (hu : U ≤ 94 + gain * b) (hcap : 94 + gain * 0.04 ≤ 1.5 * 3.96 * cap) : θ ≤ cap := by
  have hi := mul_le_mul_of_nonneg_left hb hg
  have hlo := mul_nonneg (sub_nonneg.mpr hb) hθ
  linarith only [ht, hu, hcap, hi, hlo]

/-- A variable-rate integrating-factor comparison on an actual time
interval. `Λ` is a primitive of the frequency; there is no upper rate cap. -/
theorem damped_nonnegative (F dF Λ ν : ℝ → ℝ) {T : ℝ}
    (hc : ContinuousOn F (Icc 0 T)) (hC : ContinuousOn Λ (Icc 0 T))
    (hF : ∀ t ∈ Ioo 0 T, HasDerivAt F (dF t) t)
    (hΛ : ∀ t ∈ Ioo 0 T, HasDerivAt Λ (ν t) t)
    (hineq : ∀ t ∈ Ioo 0 T, 0 ≤ dF t + ν t * F t)
    (hstart : 0 ≤ F 0) {t : ℝ} (ht : t ∈ Icc 0 T) : 0 ≤ F t := by
  have mono : MonotoneOn (fun s => F s * Real.exp (Λ s)) (Icc 0 T) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun s => dF s * Real.exp (Λ s) + F s * (Real.exp (Λ s) * ν s))
      (convex_Icc 0 T) (hc.mul (Real.continuous_exp.comp_continuousOn hC))
    · intro s hs
      rw [interior_Icc] at hs
      exact ((hF s hs).mul (hΛ s hs).exp).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      linarith only [mul_nonneg (hineq s hs) (Real.exp_pos (Λ s)).le]
  have h := mono (show 0 ∈ Icc 0 T from ⟨le_rfl, ht.1.trans ht.2⟩) ht ht.1
  exact nonneg_of_mul_nonneg_left ((mul_nonneg hstart (Real.exp_pos _).le).trans h) (Real.exp_pos _)

/-- The fuel half-trace plus 200 keV per lost ion is a subsolution of the
moment equation for either species at every nonnegative common frequency. -/
theorem fuel_differential {ν b db q dq target sink : ℝ} (hν : 0 ≤ ν) (hb : 0 ≤ b)
    (hg : 22.5 * (1 - b) ≤ target) (hs : sink ≤ 200 * db)
    (heq : dq = ν * (target - q) - sink) :
    0 ≤ (dq + 200 * db) + ν * (q - 22.5 + 200 * b) := by
  linarith only [heq, hs, mul_le_mul_of_nonneg_left hg hν, mul_nonneg hν hb]

/-- The actual surviving fuel pressure temperature exceeds 10 keV through
the first crossing. The normalization by the surviving number matters. -/
theorem fuel_temperature {q b : ℝ} (hb : b ≤ 0.04) (hq : 22.5 - 200 * b ≤ q) :
    10 < (2 / 3) * q / (1 - b) := by
  apply (lt_div_iff₀ (by linarith)).mpr
  linarith only [hb, hq]

/-- Isotropic CM emission makes the conditional lab mean alpha energy
especially tight. All energies in this statement are MeV. -/
theorem mean_alpha {kin p m eCM excess α : ℝ} (hp : 160 ≤ p) (hpu : p ≤ 165)
    (hm : 3727 ≤ m) (hku : eCM + m ≤ 7478) (hshell : kin * (eCM + m) = p ^ 2)
    (he : m ≤ eCM) (hk : 0 ≤ kin) (hboost : 0 ≤ excess) (hu : excess ≤ 0.45)
    (hα : α = kin + excess) : 3.42 < α ∧ α < 4.11 := by
  have pl := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 160) hp 2
  have pu := pow_le_pow_left₀ (by linarith : 0 ≤ p) hpu 2
  have lo := mul_le_mul_of_nonneg_left hku hk
  have hi := mul_le_mul_of_nonneg_left (show 7454 ≤ eCM + m by linarith) hk
  constructor <;> linarith only [pl, pu, lo, hi, hshell, hα, hu, hboost]

/-- Evaluated Jüttner correction for an electron and for a heavy ion. The
stronger electron allowance applies when the common target is at most 44 keV. -/
theorem thermal_defect_caps {m θ d : ℝ} (ht : 0 ≤ θ) (hu : θ ≤ 62)
    (hd : 0 ≤ d) (hmoment : (8 * m - 6 * θ) * d ≤ 15 * θ ^ 2) :
    (510 ≤ m → d ≤ 15.6) ∧ (1800000 ≤ m → d ≤ 0.005) ∧
      (510 ≤ m → θ ≤ 44 → d ≤ 7.62) := by
  constructor
  · intro hm
    exact defect_at_ceiling hm ht hu hd (by norm_num) hmoment (by norm_num)
  constructor
  · intro hm
    exact defect_at_ceiling hm ht hu hd (by norm_num) hmoment (by norm_num)
  · intro hm h44
    exact defect_at_ceiling hm ht h44 hd (by norm_num) hmoment (by norm_num)

/-- Add the four nonnegative bounds from the mild moment formulas. The
unrelaxed alpha source uses its actual cumulative birth fraction. -/
theorem charged_defect_caps {D T E A b electronCap : ℝ} (hb : b ≤ 0.04)
    (hd : D ≤ 0.005) (ht : T ≤ 0.005) (he : E ≤ 2 * electronCap)
    (ha : A ≤ 0.04 * 0.005 + 6.1 * b) :
    (electronCap ≤ 15.6 → D + T + E + A ≤ 32) ∧
      (electronCap ≤ 7.62 → D + T + E + A ≤ 16) := by
  constructor <;> intro cap <;> linarith only [cap, hb, hd, ht, he, ha]

/-- Actual charged stress after arbitrary redistribution by the common
BGK relaxation, when the four species' kinetic-minus-half-trace defects
in total stay below the supplied allowance. The first branch is
directionwise; the second uses zero conditional CM dipole. -/
theorem gate_pressure {U defect p : ℝ}
    (htrace : p = 5e19 * 1.602176634e-16 * (2 / 3) * (U - defect)) :
    (130 ≤ U → defect ≤ 32 → 523000 < p) ∧
      (210.8 ≤ U → defect ≤ 16 → 1040000 < p) := by
  constructor <;> intro hu hd <;> linarith only [hu, hd, htrace]

/-- Zero conditional CM dipole, retained charged products and sufficient
volume give at least 218.4 kPa of mean excess pressure. In a weakly bent
vessel without internal supports this exceeds the headroom of a 5.05 T ceiling
at the original normalized total cut flux. The input is N-253 static stress. -/
theorem whole_vessel_gate_peak {δ μ fluxSq mean cap : ℝ} (bend : δ ≤ 0.001)
    (mu : 0.00000125 ≤ μ) (flux : (4.999 : ℝ) ^ 2 ≤ fluxSq)
    (volume : 0.21 * 1040000 ≤ mean) (hc : 0 ≤ cap)
    (weak : fluxSq + μ * (2 - δ) * mean ≤ (1 + δ) * cap) : (5.05 : ℝ) ^ 2 < cap := by
  by_contra! small
  have ratio : 1.999 ≤ 2 - δ := by linarith only [bend]
  have product : 0 ≤ μ * (2 - δ) := mul_nonneg (by linarith only [mu]) (by linarith only [ratio])
  have low : (0.00000125 : ℝ) * 1.999 * (0.21 * 1040000) ≤ μ * (2 - δ) * mean := by
    gcongr
  have high := (mul_le_mul_of_nonneg_right (by linarith only [bend] : 1 + δ ≤ 1.001) hc).trans
    (mul_le_mul_of_nonneg_left small (by norm_num))
  linarith only [low, high, flux, weak]

end PlasmaLean.Design.CoupledCollisionalBurn
