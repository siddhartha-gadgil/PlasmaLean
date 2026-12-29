/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinPitch

/-! # Actual resonances of the pitch-weighted dipole model -/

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

namespace Dipole
open Doppler

variable {μ : Measure ℝ}

/-- An arbitrary distribution of observer cosines, including
perpendicular observation or the dipole angular law. -/
structure Observer (μ : Measure ℝ) : Prop where
  probability : IsProbabilityMeasure μ
  support : ∀ᵐ a ∂μ, |a| ≤ 1

def shift (z : ℝ × ℝ) : Shift := (1,z.1*z.2)
def emission (k : ℝ) (z : ℝ × ℝ) := freq (shift z) k
def lines (μ : Measure ℝ) (k : ℝ) := ((pitch (momentumAt k)).prod μ).map (emission k)

theorem shift_meas : Measurable shift := by unfold shift; fun_prop

theorem emission_meas (k : ℝ) : Measurable (emission k) := by
  unfold emission freq denom shift
  fun_prop

theorem Observer.product (a : Observer μ) {R : ℝ} {σ : Measure ℝ}
    (h : ∀ᵐ x ∂σ, |x| ≤ R) :
    ∀ᵐ z ∂σ.prod μ, |(shift z).2| ≤ R := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
    Measure.quasiMeasurePreserving_snd.ae a.support] with z u v
  exact (abs_mul _ _).trans_le ((mul_le_of_le_one_right (abs_nonneg _) v).trans u)

theorem Observer.fundamental (a : Observer μ) : Fundamental 1 (lines μ) := by
  have := a.probability
  constructor
  · intro k h
    have := mass_one (radius h).1
    exact (Measure.isProbabilityMeasure_map_iff (emission_meas k).aemeasurable).mpr inferInstance
  intro k h
  have j : ∀ᵐ ν ∂lines μ k, 0 < ν ∧ |mass+k-gyroHz*mass/ν| ≤ momentumAt k := by
    apply (ae_map_iff (emission_meas k).aemeasurable ?_).mpr
    · filter_upwards [a.product (Dipole.support (momentumAt k))] with z hz
      have m : allowed (shift z) := admissible le_rfl (Ioo_subset_Icc_self h) hz
      have b := (denominator m (Ioo_subset_Icc_self h)).1
      have u : 0 < gyroHz * mass := mul_pos gyro_pos mass_pos
      have eq : emission k z = gyroHz*mass/denom (shift z) k := by
        rw [emission,freq,show (shift z).1 = 1 from rfl,one_mul]
      rw [eq,div_div_cancel₀ u.ne',denom,sub_sub_cancel]
      exact ⟨div_pos u b,hz⟩
    exact (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_le (show Measurable (fun ν : ℝ => |mass+k-gyroHz*mass/ν|) by fun_prop)
        measurable_const)
  filter_upwards [j] with ν hν
  refine ⟨mass+k-gyroHz*mass/ν,hν.2,?_⟩
  rw [Real.sqrt_one,mul_one,sub_sub_cancel,mul_div_cancel₀ _ hν.1.ne']

end Dipole

end Einstein
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
