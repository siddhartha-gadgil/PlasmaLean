/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinUniformFamily

/-! # An explicit pitch-weighted fundamental emission model -/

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

/-!
At a fixed particle energy use uniform pitch cosine, weighted by
sin²(pitch) for emitted power. The resulting density of axial momentum
is 3(R²−s²)/(4R³) on the interval from −R to R. This is a scalar
dipole model with full classical power assigned to the fundamental.
The full angle-dependent Schott kernel remains outside this model. The observer cosine
distribution will be independent of kinetic energy and pitch.
-/

namespace Dipole
open Doppler

def density (R s : ℝ) := 3/(4*R^3) * (R^2-s^2)

def pitch (R : ℝ) :=
  (volume.restrict (Ioc (-R) R)).withDensity (fun s => ENNReal.ofReal (density R s))

variable {R : ℝ}

theorem nonneg (p : 0 < R) {s : ℝ} (h : s ∈ Ioc (-R) R) : 0 ≤ density R s := by
  have v := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨h.1.le,h.2⟩) 2
  rw [sq_abs] at v
  exact mul_nonneg (by positivity) (sub_nonneg.mpr v)

theorem mass_one (p : 0 < R) : IsProbabilityMeasure (pitch R) := by
  have v : IntegrableOn (density R) (Ioc (-R) R) :=
    ((show Continuous (density R) by unfold density; fun_prop).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  constructor
  rw [pitch,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal v
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ h => nonneg p h),
    ← intervalIntegral.integral_of_le (neg_le_self p.le)]
  have a : (∫ x in (-R)..R, density R x) = 1 := by
    unfold density
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
      (intervalIntegrable_const) ((show Continuous (fun x : ℝ => x^2) by fun_prop).intervalIntegrable _ _),
      intervalIntegral.integral_const,integral_pow,smul_eq_mul]
    norm_num
    field_simp
    ring
  rw [a,ENNReal.ofReal_one]

theorem support (R : ℝ) : ∀ᵐ s ∂pitch R, |s| ≤ R := by
  apply (ae_withDensity_iff (show Measurable (fun s => ENNReal.ofReal (density R s))
    by unfold density; fun_prop)).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s h _
  exact abs_le.mpr ⟨h.1.le,h.2⟩

theorem bound (p : 0 < R) :
    pitch R ≤ ENNReal.ofReal (3/(4*R)) • volume.restrict (Ioc (-R) R) := by
  rw [← withDensity_const]
  apply withDensity_mono
  filter_upwards with s
  apply ENNReal.ofReal_le_ofReal
  unfold density
  field_simp
  linarith only [sq_nonneg s]

theorem radius {k : ℝ} (h : k ∈ Ioo (0:ℝ) 55) :
    momentumAt k ∈ Ioc (0:ℝ) 244 := by
  have j := mass_pos
  have a := h.1
  have b := Doppler.admissible (n:=1) le_rfl (Ioo_subset_Icc_self h)
    (w:=momentumAt k) (abs_of_nonneg (Real.sqrt_nonneg _)).le
  exact ⟨by unfold momentumAt; positivity,le_trans (le_abs_self _) b.2⟩

end Dipole

end Einstein
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
