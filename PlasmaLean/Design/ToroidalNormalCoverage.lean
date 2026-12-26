/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.BoundedElectricFlight

/-! # A common beam direction illuminates a positive part of a torus

The material area is normalized before averaging over momentum directions.
The geometric identification of the surface-normal measure, its finite
shape perturbation and the characteristic flux are given in N-412.
-/

public section
noncomputable section
namespace PlasmaLean.Design.ToroidalNormalCoverage

open MeasureTheory PlasmaLean.Contract

/-- Two preimages of a regular normal on a ring torus. Their material
area factors add to a constant, at every aspect ratio. -/
theorem paired_round_area (R a latitude : ℝ) :
    a * (R + a * Real.cos latitude) +
      a * (R + a * Real.cos (Real.pi - latitude)) = 2 * a * R := by
  rw [Real.cos_pi_sub]
  ring

/-- The normal density relative to normalized spherical area is at least
2/π everywhere except the two null poles. -/
theorem density_floor {c : ℝ} (positive : 0 < c) (bounded : c ≤ 1) :
    2 / Real.pi ≤ 2 / (Real.pi * c) := by
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  calc
    Real.pi * c ≤ Real.pi * 1 := mul_le_mul_of_nonneg_left bounded Real.pi_pos.le
    _ = Real.pi := mul_one _

/-- Value of the stable reference cap weighted by its actual minimum
direction cosine after a normal error of 0.01. -/
theorem stable_cap_integral :
    (∫ z in (0.81 : ℝ)..1, (z - 0.01) / 2) = 0.085025 := by
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [integral_id, intervalIntegral.integral_const]
  norm_num

/-- A near-round material exposes at least this much area and weighted
area to every individual direction. -/
theorem near_round_margin :
    0.059 < 0.99 * (2 / Real.pi) * ((1 - 0.81) / 2) ∧
    0.053 < 0.99 * (2 / Real.pi) * 0.085025 := by
  constructor <;> field_simp <;> linarith [Real.pi_lt_d4]

/-- A smooth embedded torus with bounded absolute Gaussian curvature has
a second, directly measurable lower bound obtained from normal multiplicity. -/
theorem two_sheet_area {K preimage spherical : ℝ} (positive : 0 < K)
    (multiplicity : 2 * spherical ≤ K * preimage) :
    2 * spherical / K ≤ preimage := (div_le_iff₀ positive).2 (by linarith)

/-- Integration preserves a direction-independent wall estimate for every
probability law, including a point mass representing a one-sided beam. -/
theorem common_direction_law {Direction : Type*} [MeasurableSpace Direction]
    (law : Measure Direction) [IsProbabilityMeasure law] {angleCost : Direction → ℝ}
    {bound : ℝ} (integrable : Integrable angleCost law)
    (perDirection : ∀ᵐ u ∂law, bound ≤ angleCost u) :
    bound ≤ ∫ u, angleCost u ∂law := by
  calc
    bound = ∫ _ : Direction, bound ∂law := by simp
    _ ≤ ∫ u, angleCost u ∂law := integral_mono_ae (integrable_const _) integrable perDirection

/-- A missing patch or an integrated angular-law variation can spend at
most its mass on a bounded outgoing-cone cost. -/
theorem residual_coverage {whole removed variation actual : ℝ}
    (geometry : 0.053 ≤ whole) (budget : removed + variation ≤ 0.01)
    (change : whole - removed - variation ≤ actual) :
    0.043 ≤ actual := by linarith

/-- One picosecond and the first two microseconds of such moderate-energy
departures, including area change, work, and survival. -/
theorem moderate_budgets :
    let flux : ℝ := 0.97 * 0.925 * 0.999 * 3 * 0.53 * 299792458 * 26500 * 0.043
    0.48 < 1e-12 * flux ∧ 970000 < 2e-6 * flux := by norm_num

/-- The minimum original shell momentum permits the separate 350 metre
flight test under the pathwise electric exposure bound. -/
theorem high_budget :
    269000 < (2e-6 : ℝ) * 0.93 * 0.978 * 0.999 * 3 *
      (0.999 * 299792458) * 3845 * 0.043 := by norm_num

/-- A whole-wall measured curvature-area product also suffices without a
reference torus, for a common Cartesian fast pressure distribution. -/
theorem curvature_budget {product : ℝ} (positive : 0 < product)
    (shape : product ≤ 1e10) :
    0.005 < 2e-6 * (0.97 * 0.925 * 0.999 * 3 * 0.53 * 299792458 * 26500) *
      (8 * Real.pi * 0.09 / product) := by
  rw [← mul_div_assoc]
  apply (lt_div_iff₀ positive).2
  linarith [Real.pi_gt_d4]

/-- The actual interval budget rejects the stated material cohorts; the
short gate uses the independently paid initial hot-pair energy. -/
theorem no_duration {s : PulseSpec} {h : PulseHistory s.duration} {target : ℝ}
    (hq : 0 < target) (gain : 1 ≤ target) (objective : s.goal = .absorbedGain target hq)
    (short : s.duration < 4e-6 → h.fusion.total s.duration < (h.startupAbsorbed : ℝ))
    (limit : (s.wallFluxLimit : ℝ) ≤ 600)
    (finite : 4e-6 ≤ s.duration → IntervalIntegrable h.wallHeatFlux volume 0 4e-6)
    (hits : 4e-6 ≤ s.duration → 0.005 ≤ ∫ t in (0 : ℝ)..4e-6, h.wallHeatFlux t) :
    ¬ FinitePulsePerformance s h := by
  apply BufferGainDuration.no_operating_duration hq gain objective short limit
    (coverage := 5e-9) (by norm_num) finite
  intro long
  linarith only [hits long]

end PlasmaLean.Design.ToroidalNormalCoverage
