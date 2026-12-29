/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinFloor

/-! # Energy of a single photon in the classical fundamental band -/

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

/-- Planck constant in keV seconds, from the exact SI definition.
See NIST SP 959 (May 2024) https://physics.nist.gov/cuu/pdf/wallet_2022.pdf. -/
def planck := 6.62607015e-34 / Fusion.keV

def quantum (ν : ℝ) := planck * ν

theorem planck_range : planck ∈ Icc (4.13e-18:ℝ) 4.14e-18 := by
  norm_num [planck,Fusion.keV]

theorem planck_pos : 0 < planck := lt_of_lt_of_le (by norm_num) planck_range.1

/-- Field in tesla where the cold gyrofrequency, multiplied by
Planck's constant, equals the calibrated electron rest energy. -/
def critical := mass / (planck * gyroHz)

theorem critical_range : critical ∈ Ioo (4.38e9:ℝ) 4.44e9 := by
  have a := mul_pos planck_pos gyro_pos
  have lo := mul_le_mul planck_range.1 gyro_range.1 (by norm_num) planck_pos.le
  have hi := mul_le_mul planck_range.2 gyro_range.2 gyro_pos.le (by norm_num)
  rw [critical,mem_Ioo,lt_div_iff₀ a,div_lt_iff₀ a]
  have h : 510 < mass := mass_bounds.1
  have j : mass < 511 := mass_bounds.2.1
  exact ⟨by linarith only [h,hi],by linarith only [j,lo]⟩

variable {b ν k : ℝ} {S : ℝ → Measure ℝ}

theorem quantum_floor (h : lowEdge b < ν) : 7.2e-8 * √b < quantum ν := by
  have l : 17.5e9 * √b ≤ lowEdge b := by
    rw [lowEdge,le_div_iff₀ doppler_pos,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by linarith only [gyro_range.1,doppler_range.2])
      (sqrt_nonneg _)
  have n := mul_lt_mul_of_pos_left (l.trans_lt h) planck_pos
  exact lt_of_le_of_lt (le_trans (b:=4.13e-18 * (17.5e9 * √b))
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) (sqrt_nonneg _))
    (mul_le_mul_of_nonneg_right planck_range.1 (by positivity))) n

/-- Even a single photon at these frequencies would exceed the
particle's entire kinetic energy. This rejects a literal emission
interpretation, independently of how the incident modes are occupied. -/
theorem Fundamental.over_budget (s : Fundamental b S)
    (field : (8e8:ℝ)^2 ≤ b) (hk : k ∈ Ioo (0:ℝ) 55) :
    ∀ᵐ ν ∂S k, k < quantum ν := by
  have p : 0 < b := lt_of_lt_of_le (by norm_num) field
  filter_upwards [(s.band p ⟨le_rfl,le_rfl⟩).support k hk] with ν h
  have j : 8e8 ≤ √b := le_sqrt_of_sq_le field
  linarith only [hk.2,j,quantum_floor h.1]

/-- Any energy-conserving spontaneous one-photon transition with
no external work would leave nonnegative final kinetic energy. -/
def affordable_transition (k ν : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ mass + k = mass + K + quantum ν

theorem Fundamental.no_transition (s : Fundamental b S)
    (field : (8e8:ℝ)^2 ≤ b) (hk : k ∈ Ioo (0:ℝ) 55) :
    ¬ ∀ᵐ ν ∂S k, affordable_transition k ν := by
  intro h
  have := s.probability k hk
  obtain ⟨ν,⟨K,p,e⟩,u⟩ := (h.and (s.over_budget field hk)).exists
  linarith only [p,e,u]


end Einstein
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
