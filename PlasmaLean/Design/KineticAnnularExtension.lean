/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.TransportedThermalEdge
import Mathlib.Tactic

/-! # Closed finite-pulse transport from initial data on the shaped vessel

Cold wall recurrences are allowed. For the time-varying part we retain two
near-parallel shells whose rays have a unique material encounter on the gate.
-/

public section
noncomputable section
namespace PlasmaLean.Design.KineticAnnularExtension

open Set MeasureTheory

/-- An angular-turn estimate for a shell close to either sign of the field:
the initial small pitch multiplies the gyrofrequency. The bound remains
uniform in the very narrow normal angular aperture. -/
theorem single_encounter_window {η turn signed : ℝ} (opening : 0 < η)
    (bend : turn ≤ (3 * η + η / 8 + turn) / 32)
    (low : η - turn - η / 8 ≤ signed) (high : signed ≤ 2 * η + turn + η / 8) :
    0.77 * η < signed ∧ signed < 2.25 * η := by constructor <;> linarith

/-- The resulting layer swept before material incidence fits in 0.203 mm
during the entire pulse although its particles travel almost at light speed. -/
theorem shell_clearance {z t : ℝ} (gate : t ≤ 1.5)
    (depth : z ≤ 2.25 * 2e-13 * 299792458 * t) : z < 0.000203 := by linarith

/-- Approximate conservation of the tangential canonical momentum confines
every cold electron or deuteron seen at the material to this launch collar. -/
theorem cold_clearance {z B r slip : ℝ} (inside : 0 ≤ z) (field : 4.9 ≤ B)
    (radius : r ≤ 2e-24) (drift : slip ≤ 0.1 * 2e-24)
    (coordinate : 1.602176634e-19 * B * z ≤ 2 * r + slip) : z < 6e-6 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr field) inside, coordinate, radius, drift]

/-- At 5.2 T one may take all selected shell momenta above 1.21e-8 kg m/s.
The underlying turning frequency is at most qBc/r with physical constants. -/
theorem gyro_clock {r Ω : ℝ} (support : 1.21e-8 ≤ r) (pos : 0 ≤ Ω)
    (shell : Ω * r ≤ 1.602176634e-19 * 5.2 * 299792458) : 1.5 * Ω < 1 / 32 := by
  linarith only [shell, mul_le_mul_of_nonneg_left support pos]

/-- Solve independently for the two high populations' positive counts. The
prescribed total shell density is measured relative to its reference reserve
and its required scalar pressure in units of that reserve times the low cost. -/
theorem positive_shells {count pressure : ℝ} (n : count ∈ Icc 0.95 1.05)
    (p : pressure ∈ Icc 2.1 5) :
    ∃ lo hi : ℝ, 0.35 ≤ lo ∧ 0.15 ≤ hi ∧ lo + hi = count ∧ lo + 8 * hi = pressure := by
  refine ⟨(8 * count - pressure) / 7, (pressure - count) / 7, ?_, ?_, ?_, ?_⟩
  · linarith [n.1, p.2]
  · linarith [p.1, n.2]
  · ring
  · ring

/-- Retune two independent tangential angular moments without changing the
number or scalar pressure of either shell. The unknowns are the amplitudes
of its two signed angular harmonics in a fixed tangential coordinate. -/
theorem cancel_moments {a b c d : ℝ} (nondegenerate : a * d - b * c ≠ 0)
    (velocity momentum : ℝ) :
    ∃ x y : ℝ, a * x + b * y = -velocity ∧ c * x + d * y = -momentum := by
  refine ⟨(b * momentum - d * velocity) / (a * d - b * c),
    (c * velocity - a * momentum) / (a * d - b * c), ?_, ?_⟩ <;>
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div] <;>
    apply (div_eq_iff nondegenerate).mpr <;> ring

/-- A nonzero separation of mean momentum-to-velocity ratios of two packets
makes the corresponding tangential velocity and momentum matrix invertible. -/
theorem moment_determinant {v₁ v₂ r₁ r₂ : ℝ} (first : 0 < v₁) (second : 0 < v₂)
    (order : r₁ / v₁ < r₂ / v₂) : 0 < v₁ * r₂ - v₂ * r₁ := by
  have h := (div_lt_div_iff₀ first second).mp order
  linarith

/-- The selected signal may be programmed on the initial slice alone when
the map from a unique incoming wall event to its initial state is injective.
The initial perturbation is identically zero everywhere else. -/
theorem program_initial {Hits States : Type*} (start : Hits → States)
    (one : Function.Injective start) (signal : Hits → ℝ) (limit : ℝ) (positive : 0 ≤ limit)
    (bounded : ∀ a, signal a ∈ Icc 0 limit) :
    ∃ init : States → ℝ, (∀ a, init (start a) = signal a) ∧
      (∀ s, init s ∈ Icc 0 limit) ∧ ∀ s, s ∉ range start → init s = 0 := by
  classical
  refine ⟨Function.extend start signal (fun _ => 0), fun a => one.extend_apply signal _ a, ?_, ?_⟩
  · intro s
    by_cases inRange : ∃ a, start a = s
    · obtain ⟨a, rfl⟩ := inRange
      rw [one.extend_apply]
      exact bounded a
    · rw [Function.extend_apply' signal _ s inRange]
      exact ⟨le_rfl, positive⟩
  · exact fun s absent => Function.extend_apply' signal _ s absent

/-- Liouville's incidence-to-initial-state change of variables charges the
stored energy of the whole signal exactly once. Here μ is the incoming
crossing measure on the gate and its pushforward is the used initial set. -/
theorem first_hit_stock {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (start : A → B) (meas : Measurable start) (energy : B → ℝ)
    (cost : A → ℝ) (finite : Integrable energy (Measure.map start μ))
    (calibration : ∀ᵐ a ∂μ, energy (start a) = cost a) :
    (∫ x, energy x ∂Measure.map start μ) = ∫ a, cost a ∂μ := by
  rw [integral_map meas.aemeasurable finite.aestronglyMeasurable]
  exact integral_congr_ae calibration

/-- Nominal gross wall heat and prepared high-shell stock per unit area.
The cap charges the true incoming normal cosine, not the signed flux. -/
theorem material_cost {high cold : ℝ}
    (cone : high ≤ (3 / 2 : ℝ) * 299792458 * 4e-13 * 955137)
    (other : cold ≤ 252) : high + cold < 425 ∧ 1.5 * high < 258 := by
  constructor <;> linarith

end PlasmaLean.Design.KineticAnnularExtension
