/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinDipole

/-! # The odd Doppler correction vanishes for the weighted pitch distribution -/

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
variable {R k : ℝ} {μ : Measure ℝ}

theorem axial_zero (p : 0 < R) : (∫ s, s ∂pitch R) = 0 := by
  have f : Measurable (fun s => ENNReal.ofReal (density R s)) := by unfold density; fun_prop
  rw [pitch,integral_withDensity_eq_integral_toReal_smul f
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have eq : (fun s => (ENNReal.ofReal (density R s)).toReal • s) =ᵐ[volume.restrict (Ioc (-R) R)]
      (fun s => 3/(4*R^3) * (R^2*s-s^3)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s h
    rw [ENNReal.toReal_ofReal (nonneg p h),smul_eq_mul,density]
    ring
  rw [integral_congr_ae eq,← intervalIntegral.integral_of_le (neg_le_self p.le),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
      ((show Continuous (fun x : ℝ => R^2*x) by fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun x : ℝ => x^3) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,integral_id,integral_pow]
  ring

theorem Observer.mean_denom (a : Observer μ) (h : k ∈ Ioo (0:ℝ) 55) :
    (∫ z, denom (shift z) k ∂(pitch (momentumAt k)).prod μ) = mass+k := by
  have := mass_one (radius h).1
  have := a.probability
  have i : Integrable (fun x : ℝ => x) (pitch (momentumAt k)) :=
    .of_bound measurable_id.aestronglyMeasurable _
      ((Dipole.support (momentumAt k)).mono fun _ m => (Real.norm_eq_abs _).trans_le m)
  have j : Integrable (fun x : ℝ => x) μ :=
    .of_bound measurable_id.aestronglyMeasurable _
      (a.support.mono fun _ m => (Real.norm_eq_abs _).trans_le m)
  unfold denom shift
  simp only
  rw [integral_sub (integrable_const _) (i.mul_prod j),integral_const,probReal_univ,
    one_smul,integral_prod_mul (fun x : ℝ => x) (fun x : ℝ => x),axial_zero (radius h).1,
    zero_mul,sub_zero]

theorem Observer.mean_inverse (a : Observer μ) (h : k ∈ Ioo (0:ℝ) 55) :
    (∫ ν, gyroHz / ν ∂lines μ k) = (mass+k)/mass := by
  have m : Measurable (fun ν : ℝ => gyroHz / ν) := by fun_prop
  rw [lines,integral_map (emission_meas k).aemeasurable m.aestronglyMeasurable,
    ← a.mean_denom h,← integral_div]
  apply integral_congr_ae
  filter_upwards with z
  have p := gyro_pos
  have y := mass_pos
  rw [emission,freq,show (shift z).1 = 1 from rfl,one_mul,div_div_eq_mul_div]
  field_simp

end Dipole

end Einstein
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
