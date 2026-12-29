/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinDiluteStock

/-! # Volume, time and spectral factors in microscopic readings -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open GraphMetric GraphMetric.Cuts Mild.Pulse.Spatial

namespace Einstein

open Gyro Filter Topology

namespace Hue

variable {a : ℝ} (ha : 0 < a)

theorem power_shift (μ : Measure ℝ) (b : ℝ) (a : ℝ) :
    physical μ (b/a) = Similarity.radiation a⁻¹ (physical μ b) := by
  funext k
  rw [physical,physical,Similarity.radiation,Similarity.radiation,Similarity.radiation,
    Measure.map_smul _ (by fun_prop),smul_smul,← ENNReal.ofReal_mul (sq_nonneg _),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rw [show (b/a)^2 = (a⁻¹)^2*b^2 by ring]
  congr 2
  funext ν
  simp
  ring

include ha

/-- Both readings are in keV per second per reference density 10²⁰.
Converting the diluted reading back to keV per original unit of
time per initial electron therefore introduces a⁴. -/
theorem emission_shift (B : Space) (phase : Measure Space) :
    a^4 * Gyro.observed (a⁻¹ • B) (ENNReal.ofReal ((a^2)⁻¹) • phase) =
      Gyro.observed B phase := by
  have e (v : Space) : Gyro.single (a⁻¹ • B) v = (a^2)⁻¹ * Gyro.single B v := by
    unfold Gyro.single
    rw [← crossBilinear_apply,map_smul,smul_apply,crossBilinear_apply,norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr ha).le]
    ring
  unfold Gyro.observed
  simp_rw [e]
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    integral_const_mul]
  field_simp

/-- Physical return per 10²⁰ falls by a³ for a fixed energy per particle.
The rate in original time, per initial electron, increases by a. -/
theorem return_shift (μ : Measure ℝ) (b : ℝ) (θ : ℝ → ℝ) (phase : Measure Space) :
    a^4 * returnPower (physical μ (b/a)) (shift a θ)
      (ENNReal.ofReal ((a^2)⁻¹) • phase) =
      a * returnPower (physical μ b) θ phase := by
  have e : shift a θ = Similarity.light a⁻¹ a θ := by
    funext ν
    simp [shift,Similarity.light,mul_comm]
  rw [power_shift,e,Similarity.returned (inv_pos.mpr ha)]
  unfold returnPower
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  field_simp

end Hue

end Einstein
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
