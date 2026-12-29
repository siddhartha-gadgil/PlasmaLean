/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGyroMoment

/-! # Cyclotron heating under a flat Rayleigh–Jeans brightness -/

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
We use the classical, angle-averaged Einstein relation including stimulated
emission as the additional radiation law. See Katarzyński, Ghisellini,
Svensson and Gracia, A&A (2006), equations (13) and (15),
https://arxiv.org/abs/astro-ph/0602183. The spectrum may be a measure.
Here brightness means c²Iν/(2ν²) in keV, hence the integral with
respect to the power spectrum enters before the energy derivative.
-/

/-- Relativistic density of momentum states per kinetic energy, without
the common constant that cancels in the logarithmic derivative. -/
def states (m k : ℝ) := (m+k) * √(k*(2*m+k))

/-- Response per unit brightness and per unit coefficient of squared
momentum in the total angle-averaged emissivity. -/
def weight (m k : ℝ) := 3*(m+k) + 2*pressureAt m k

/-- The classical Einstein law in energy coordinates, evaluated for
positive kinetic energy. No isotropic spectrum is inferred here. -/
def heating (m : ℝ) (P : ℝ → Measure ℝ) (θ : ℝ → ℝ) (k : ℝ) :=
  deriv (fun y => states m y * ∫ ν, θ ν ∂P y) k / states m k

variable {m k : ℝ}

theorem states_pos (p : 0 < m) (h : 0 < k) : 0 < states m k := by
  unfold states
  positivity

theorem derivative (p : 0 < m) (h : 0 < k) (q : ℝ) :
    HasDerivAt (fun y => states m y * (q*(y*(2*m+y))))
      (states m k * (q * weight m k)) k := by
  have a := (hasDerivAt_id' k).const_add m
  have b := (hasDerivAt_id' k).mul ((hasDerivAt_id' k).const_add (2*m))
  have d : 0 < k*(2*m+k) := by positivity
  have e := sqrt_pos.mpr d
  have r := a.mul (b.sqrt d.ne')
  convert r.mul (b.const_mul q) using 1
  · rfl
  unfold states weight pressureAt
  simp only [Pi.mul_apply]
  have v := sq_sqrt d.le
  have l : 0 < m+k := by positivity
  field_simp
  rw [mul_comm 2 m] at v
  linear_combination 2*q*(m+k)^2*v

/-- No line profile or bandwidth enters this sum rule. A flat
brightness is required only on the emission spectra near k. -/
theorem heating_eq (p : 0 < m) (h : 0 < k) {P : ℝ → Measure ℝ}
    {θ : ℝ → ℝ} {T q : ℝ}
    (total : ∀ᶠ y in 𝓝 k, (P y).real univ = q*(y*(2*m+y)))
    (flat : ∀ᶠ y in 𝓝 k, ∀ᵐ ν ∂P y, θ ν = T) :
    heating m P θ k = T * q * weight m k := by
  have e : HasDerivAt (fun y => states m y * ∫ ν, θ ν ∂P y)
      (states m k * (T * q * weight m k)) k := by
    apply (derivative p h (T*q)).congr_of_eventuallyEq
    filter_upwards [total,flat] with y hy a
    rw [integral_congr_ae a,integral_const,smul_eq_mul,hy]
    ring
  rw [heating,e.deriv,mul_div_cancel_left₀ _ (states_pos p h).ne']

/-- Continuous extension of the single-electron response at rest. -/
theorem weight_at_zero (p : 0 < m) :
    Tendsto (weight m) (𝓝[>] 0) (𝓝 (3*m)) := by
  have c : ContinuousAt (weight m) 0 :=
    (continuousAt_const.mul (continuousAt_const.add continuousAt_id)).add
      (continuousAt_const.mul (Profile.pressure_cont p le_rfl))
  have j : weight m 0 = 3*m := by simp [weight,pressureAt]
  simpa only [j] using c.continuousWithinAt (s := Ioi 0) |>.tendsto

end Einstein
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
