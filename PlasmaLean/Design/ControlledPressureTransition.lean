/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.FullBufferTracking
import Mathlib.Tactic

/-! # Pressure feedback in a graded reacting transition -/

public section
namespace PlasmaLean.Design.ControlledPressureTransition

open Set
open scoped Topology

/-- The denominator uses the pressure of the actual gas, so the prescribed
slope follows before one assumes any tracking identity. -/
theorem feedback {flux source matched measured slope : ℝ} (reserve : matched ≠ measured) :
    -flux + source + ((slope + flux - source) / (matched - measured)) *
        (matched - measured) = slope := by
  field_simp [sub_ne_zero.mpr reserve]
  ring

/-- The same-state moment law with the desired slope tracks the
entire requested pressure history from a single initial match. -/
theorem gate_tracking {p h slope : ℝ → ℝ} {a b : ℝ} (initial : p a = h a)
    (gas : ∀ t ∈ uIcc a b, HasDerivAt p (slope t) t)
    (core : ∀ t ∈ uIcc a b, HasDerivAt h (slope t) t)
    (integrable : IntervalIntegrable slope MeasureTheory.volume a b) : p b = h b := by
  have one := intervalIntegral.integral_eq_sub_of_hasDerivAt gas integrable
  have two := intervalIntegral.integral_eq_sub_of_hasDerivAt core integrable
  linarith

theorem positive_buffer_control {pressureError flux source slope reserve : ℝ}
    (buffer : 3863 < reserve) (perturb : |pressureError| ≤ 1800)
    (ramp : 12000 < slope) (sourceError : |flux - source| ≤ 6000) :
    0 < (slope + flux - source) / (reserve + pressureError) := by
  apply div_pos <;> linarith [(abs_le.mp perturb).1, (abs_le.mp sourceError).1]

/-- The shrinking analytic radius cancels the loss of one spatial
derivative before Gronwall is applied. -/
theorem analytic_budget {N D derivative radiusSlope lengthInv C L : ℝ}
    (positive : 0 ≤ D) (reserve : radiusSlope + L * lengthInv ≤ 0)
    (estimate : derivative ≤ C * N + (radiusSlope + L * lengthInv) * D) :
    derivative ≤ C * N := by
  linarith only [estimate, mul_nonpos_of_nonpos_of_nonneg reserve positive]

/-- The electron thermal defect at ignition follows from Jensen for
K²/(2(K+m)) and a 512 keV upper bound for its rest energy. -/
theorem hot_capacity {u d mass ce ci ct cbar : ℝ}
    (massUpper : mass ≤ 512) (pos : 0 < u + mass) (stock : 22.5 ≤ u)
    (jensen : u ^ 2 ≤ d * (2 * (u + mass))) (thermal : u = 22.5 + d)
    (electron : u / 15 ≤ ce) (ionD : 1.5 ≤ ci) (ionT : 1.5 ≤ ct)
    (average : 4 * cbar = 2 * ce + ci + ct) : 1.515 < cbar := by
  by_contra! low
  have du : d ≤ 0.45 := by linarith
  have rhs := mul_le_mul_of_nonneg_right du (show 0 ≤ 2 * (u + mass) by linarith)
  nlinarith only [jensen, rhs, massUpper, stock, thermal, du, sq_nonneg (u - 22.5)]

/-- In keV of pressure moment per true initial event, the matched
pressure rises over 16 keV less than the raw pressure. -/
theorem hot_negative_leverage {a g cap target raw : ℝ} (release : 3020 ≤ a)
    (capacity : 1.515 ≤ cap) (count : g ≤ 22.502)
    (matchSlope : (target + 15) * cap = a + g)
    (rawSlope : (2 / 3 : ℝ) * (a - 6.1) ≤ raw) : target + 16 < raw := by
  by_contra! bad
  have t : 0 ≤ target + 15 := by linarith
  have cmp := mul_le_mul_of_nonneg_left capacity t
  linarith only [bad, release, count, matchSlope, rawSlope, cmp]

theorem hot_slope_SI {eventRate d : ℝ} (count : 0.0105 ≤ eventRate)
    (gap : d ≤ -(16 * (5e19 * 1.602176634e-16) * eventRate)) : d < -1345 := by linarith

theorem negative_after_ignition {lever : ℝ → ℝ} {d : ℝ} (start : lever 0 = 0)
    (slope : HasDerivAt lever d 0) (negative : d < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), lever t < 0 := by
  have estimate := slope.tendsto_slope_zero_right.eventually_lt_const negative
  filter_upwards [estimate, self_mem_nhdsWithin] with t ht htpos
  simp only [zero_add, start, sub_zero, smul_eq_mul] at ht
  by_contra! nonneg
  exact (not_lt_of_ge (mul_nonneg (inv_nonneg.mpr (le_of_lt htpos)) nonneg)) ht

/-- A smooth spatial connector between the hot and buffer branches
has a point where relaxation cannot correct the pressure slope. -/
theorem crossing_compatibility {lever rate q slope : ℝ → ℝ}
    (cont : ContinuousOn lever (Icc (0 : ℝ) 1))
    (hot : lever 0 < 0) (cold : 0 < lever 1)
    (law : ∀ x ∈ Icc (0 : ℝ) 1, slope x = q x + rate x * lever x) :
    ∃ x ∈ Icc (0 : ℝ) 1, lever x = 0 ∧ slope x = q x := by
  obtain ⟨x, hx, hzero⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) cont
    (show (0 : ℝ) ∈ Icc (lever 0) (lever 1) from ⟨hot.le, cold.le⟩)
  exact ⟨x, hx, hzero, by simpa only [hzero, mul_zero, add_zero] using law x hx⟩

/-- The streaming moment in the radial packet system. -/
theorem streaming_moment_basis {e m : ℝ} (pos : e ≠ 0) :
    (e - m ^ 2 / e) * (1 - m ^ 2 / e ^ 2) =
      e - 2 * m ^ 2 / e + m ^ 4 / e ^ 3 := by
  field_simp
  ring

/-- First pressure derivative for the linear tritium depletion and
the independently retuned electron energy. -/
theorem rim_initial_slope {s S v : ℝ} (positive : 0 < v) :
    (1 - s) * S + v * (s * S / v) = S := by
  field_simp
  ring

/-- The lower thermal triton speed and the cold/shell D subtraction
cannot have equal current response to a nonconstant composition. -/
theorem graded_current_cost {triton removed : ℝ} (hot : 1e-5 < triton)
    (cold : removed < 1.7e-8) :
    1.19e12 < 1.602176634e-19 * 5e19 * 299792458 ^ 2 * (triton - removed) / 6 := by
  linarith

theorem buffer_speed_bounds :
    (3 : ℝ) * 0.46 / (1.505e22 * 1.87e6 * 1.602176634e-16) +
      45 / (1000 * 2.80e6) < 1.7e-8 ∧
    (1e-5 : ℝ) < 2 * 15 / (2.82e6 + 3 * 15) := by norm_num

/-- The fifth electron radial observable fixes the previously missing
inverse-square moment of total relativistic energy. -/
theorem speed_moment_basis {E m : ℝ} (pos : E ≠ 0) :
    E ^ 2 * (1 - m ^ 2 / E ^ 2) = E ^ 2 - m ^ 2 := by
  field_simp

/-- Signed speed-square flux and the Maxwell derivatives are tested
at an arbitrary Cartesian component of the physical fields. -/
theorem launch_maxwell {current currentSlope fieldSlope fieldSecond curlSlope
      speedMomentGradient perm cSq : ℝ} (positive : 0 < perm)
    (parity : current = 0) (constant : speedMomentGradient = 0)
    (kinetic : 3 * currentSlope = -speedMomentGradient) (faraday : curlSlope = 0)
    (ampere : perm * fieldSlope = -current)
    (ampereSlope : perm * fieldSecond = perm * cSq * curlSlope - currentSlope) :
    currentSlope = 0 ∧ fieldSlope = 0 ∧ fieldSecond = 0 := by
  have js : currentSlope = 0 := by linarith
  rw [parity, neg_zero] at ampere
  rw [faraday, mul_zero, js, sub_zero] at ampereSlope
  exact ⟨js, (mul_eq_zero.mp ampere).resolve_left positive.ne',
    (mul_eq_zero.mp ampereSlope).resolve_left positive.ne'⟩

/-- The relativistic magnetic current moment is a mass-weighted
difference of the two already fixed scalar-pressure moments. -/
theorem magnetic_current_weight {w speed gamma mass c : ℝ}
    (g : gamma ≠ 0) (m : mass ≠ 0) (light : c ≠ 0)
    (weight : 3 * w = gamma * mass * speed ^ 2)
    (shell : gamma ^ 2 * (c ^ 2 - speed ^ 2) = c ^ 2) :
    speed ^ 2 / (gamma * mass) =
      3 * (w - w * speed ^ 2 / c ^ 2) / mass ^ 2 := by
  have factor : c ^ 2 - speed ^ 2 = c ^ 2 / gamma ^ 2 :=
    (eq_div_iff (pow_ne_zero _ g)).mpr (by linarith only [shell])
  symm
  calc
    _ = (3 * w) * (c ^ 2 - speed ^ 2) / (c ^ 2 * mass ^ 2) := by field_simp
    _ = _ := by rw [weight, factor]; field_simp

/-- Fixed total pressure and streaming moment put the transverse
magnetic-current response beyond the remaining radial electron freedom. -/
theorem forced_transverse_coefficient {lepton triton tritonDensity electronSlope : ℝ}
    (lighter : triton < lepton) (occupied : 0 < tritonDensity)
    (fixedTotal : electronSlope - tritonDensity = 0) :
    0 < lepton * electronSlope - triton * tritonDensity := by
  have h := mul_pos (sub_pos.mpr lighter) occupied
  rw [sub_eq_zero.mp fixedTotal]
  linarith

end PlasmaLean.Design.ControlledPressureTransition
