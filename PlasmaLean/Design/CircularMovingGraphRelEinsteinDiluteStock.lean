/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinInverseFamily

/-! # Frequency dilation and photon energy per initial electron -/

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

/-- Dilating lengths and times by a² and dividing the electron density
by a² sends a group at frequency ν to ν/a with brightness multiplied
by a. This is a prescription for a different preparation. -/
def shift (a : ℝ) (θ : ℝ → ℝ) (ν : ℝ) := a * θ (a*ν)

/-- Physical energy in the group per initial electron, in keV, when
the initial density is 10²⁰/a² per cubic metre. -/
def perElectron (a : ℝ) (θ : ℝ → ℝ) := a^2 * stock θ

variable {a : ℝ} (ha : 0 < a)
include ha

theorem stock_shift (θ : ℝ → ℝ) : perElectron a (shift a θ) = stock θ := by
  let f := fun ν => modeDensity ν * θ ν
  have v (ν : ℝ) : modeDensity ν * shift a θ ν = a⁻¹ * f (a*ν) := by
    unfold shift f modeDensity
    field_simp
  unfold perElectron stock
  simp_rw [v]
  rw [integral_const_mul,Measure.integral_comp_mul_left f a,smul_eq_mul,
    abs_of_pos (inv_pos.mpr ha)]
  change a^2 * (a⁻¹ * (a⁻¹ * ∫ ν, f ν)) = ∫ ν, f ν
  field_simp

theorem shade_shift (L H A : ℝ) :
    shift a (shade L H A) = shade (L/a) (H/a) A := by
  funext ν
  unfold shift shade
  by_cases h : a*ν ∈ Ioc L H
  · have e : ν ∈ Ioc (L/a) (H/a) := by
      rw [mem_Ioc,div_lt_iff₀ ha,le_div_iff₀ ha,mul_comm ν]
      exact h
    rw [indicator_of_mem h,indicator_of_mem e,mul_div_assoc']
    simp only [div_eq_mul_inv,mul_inv]
    field_simp
  have e : ν ∉ Ioc (L/a) (H/a) := by
    rw [mem_Ioc,div_lt_iff₀ ha,le_div_iff₀ ha,mul_comm ν]
    exact h
  rw [indicator_of_notMem h,indicator_of_notMem e,mul_zero]

theorem range_shift {m M b : ℝ} (p : 0 < m) (u : b^2 ∈ Icc m M) :
    lowEdge (m/a^2) = lowEdge m/a ∧ highEdge (M/a^2) = highEdge M/a ∧
    (b/a)^2 ∈ Icc (m/a^2) (M/a^2) := by
  have hi := p.trans_le (u.1.trans u.2)
  unfold lowEdge highEdge
  rw [sqrt_div p.le,sqrt_div hi.le,sqrt_sq ha.le,div_pow]
  exact ⟨by ring,by ring,div_le_div_of_nonneg_right u.1 (sq_nonneg _),
    div_le_div_of_nonneg_right u.2 (sq_nonneg _)⟩

end Hue

end Einstein
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
