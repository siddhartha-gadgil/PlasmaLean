/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! # Dynamic electric stress after subtracting the magnetic C4 equation -/

public section
noncomputable section
namespace PlasmaLean.Design.DynamicPressureSupport

open MeasureTheory Polynomial

/-- Subtract the magnetic force, including the Maxwell displacement
current, from the actual spatial momentum equation. These are components. -/
theorem electric_remainder {mechanical charge electricDisplacement magnetic static : ℝ}
    (kinetic : mechanical = charge + magnetic - static)
    (ampere : magnetic = static - electricDisplacement) :
    mechanical = charge - electricDisplacement := by linarith

/-- The first Cartesian component of the remaining Maxwell stress.
Here dyx is ∂y E_x, and likewise for the other four spatial derivatives. -/
theorem electric_stress_component (Ex Ey Ez divE dyx dxy dzx dxz : ℝ) :
    divE * Ex + Ey * (-(dxy - dyx)) - Ez * (-(dzx - dxz)) =
      divE * Ex + Ey * dyx + Ez * dzx - Ey * dxy - Ez * dxz := by ring

/-- Contraction of the electric stress with the distance-to-central-circle
probe. The three squared field components use the true cylindrical frame. -/
theorem meridional_contraction (radial toroidal vertical curvature : ℝ) :
    (2 + curvature) * (radial + toroidal + vertical) / 2 -
      (radial + curvature * toroidal + vertical) =
    toroidal + curvature * (radial + vertical - toroidal) / 2 := by ring

theorem meridional_lower {poloidal toroidal curvature δ : ℝ}
    (p : 0 ≤ poloidal) (t : 0 ≤ toroidal) (small : |curvature| ≤ δ) :
    toroidal - δ / 2 * (poloidal + toroidal) ≤
      toroidal + curvature * (poloidal - toroidal) / 2 := by
  have both := abs_le.mp small
  nlinarith only [mul_le_mul_of_nonneg_right both.1 p, mul_le_mul_of_nonneg_right both.2 t]

/-- The shaped force bound survives a volume-time integral. The surface
charge term is nonnegative because the meridional probe points outward. -/
theorem toroidal_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {az full contraction : X → ℝ} {δ ε boundary observed : ℝ}
    (permittivity : 0 ≤ ε) (surface : 0 ≤ boundary)
    (law : observed = ε * ((∫ x, contraction x ∂μ) + boundary))
    (pointwise : ∀ᵐ x ∂μ, az x - δ / 2 * full x ≤ contraction x)
    (ia : Integrable az μ) (it : Integrable full μ) (ic : Integrable contraction μ) :
    ε * ((∫ x, az x ∂μ) - δ / 2 * (∫ x, full x ∂μ)) ≤ observed := by
  have cmp := integral_mono_ae (ia.sub (it.const_mul (δ/2))) ic pointwise
  change (∫ x, az x - δ/2 * full x ∂μ) ≤ ∫ x, contraction x ∂μ at cmp
  rw [integral_sub ia (it.const_mul (δ/2)), integral_const_mul] at cmp
  rw [law]
  exact mul_le_mul_of_nonneg_left (by linarith only [cmp, surface]) permittivity

theorem actual_aspect : (1.00034 : ℝ) / (2^45 - 1.00034) < 3e-14 := by norm_num

theorem cyclic_toroidal {az full ε : ℝ} (pos : 0 < ε)
    (zero : ε * (az - 3e-14 / 2 * full) ≤ 0) : az ≤ 1.5e-14 * full := by
  have h := nonpos_of_mul_nonpos_right zero pos
  linarith

theorem drive_price {az full ε cost : ℝ} (azimuthal : 1e16 ≤ az)
    (electric : full ≤ 4e16) (permittivity : 8.85e-12 ≤ ε)
    (measured : ε * (az - 1.5e-14 * full) ≤ cost) : 88499 < cost := by
  have pos : 0 ≤ az - 1.5e-14 * full := by linarith
  linarith only [measured, mul_le_mul_of_nonneg_right permittivity pos,
    azimuthal, electric]

/-- The endpoint impulse and temporal virial control the variance of the
electric field. In the fixed-charge, zero-residual closed cycle it vanishes. -/
theorem cycle_rigidity {variance boundary endImpulse mechanical ε : ℝ}
    (positive : 0 < ε) (nonneg : 0 ≤ variance) (surface : 0 ≤ boundary)
    (reset : endImpulse = 0) (balance : mechanical = 0)
    (virial : ε / 2 * (variance + boundary) = mechanical + ε * endImpulse) :
    variance = 0 := by
  rw [reset, balance, mul_zero, add_zero] at virial
  have h : variance + boundary = 0 := by
    apply (mul_eq_zero.mp virial).resolve_left
    positivity
  linarith

/-- Subtracting the electrostatic virial of the time-mean from the full
field virial keeps the *mean* Coulomb force and the boundary variance. -/
theorem centered_virial {full mean variance wall wallMean wallVariance
    impulse material coulomb ε : ℝ}
    (volumeSplit : full = mean + variance) (wallSplit : wall = wallMean + wallVariance)
    (dynamic : material + impulse = ε / 2 * (full + wall))
    (electrostatic : coulomb = ε / 2 * (mean + wallMean)) :
    ε / 2 * (variance + wallVariance) = material + impulse - coulomb := by
  rw [dynamic, electrostatic, volumeSplit, wallSplit]
  ring

/-- The Dirichlet estimate for the mean field prices the mean charge
required by an electric fluctuation in a mechanically compensated cycle. -/
theorem mean_charge_price {ε fluct field charge length poincare : ℝ}
    (ep : 0 < ε) (q : 0 ≤ charge) (radius : 0 ≤ length)
    (virial : ε / 2 * fluct ≤ length * charge * field)
    (gauss : ε * field ≤ poincare * charge) :
    ε^2 * fluct ≤ 2 * length * poincare * charge^2 := by
  nlinarith only [mul_le_mul_of_nonneg_left virial ep.le,
    mul_le_mul_of_nonneg_left gauss (mul_nonneg radius q)]

/-- Two different samples of a nonlinear single-profile magnetic drive
recover the cross product of its vector potential and its own curl. -/
theorem two_amplitudes {base self a b : ℝ} (diff : a ≠ b)
    (first : base + a * self = 0) (second : base + b * self = 0) : self = 0 := by
  exact (mul_eq_zero.mp (show (a-b)*self = 0 by linarith)).resolve_left (sub_ne_zero.mpr diff)

/-- The coefficient of the highest possible time power in a component
minor of two polynomial vector fields. Vanishing on any infinite set of
physical times suffices, regardless of individual component degree drops. -/
theorem top_cross_minor {a b c d : ℝ[X]} {j k : ℕ} {times : Set ℝ}
    (many : times.Infinite)
    (hz : ∀ t ∈ times, a.eval t * b.eval t = c.eval t * d.eval t)
    (ha : a.natDegree ≤ j) (hc : c.natDegree ≤ j)
    (hb : b.natDegree ≤ k) (hd : d.natDegree ≤ k) :
    a.coeff j * b.coeff k = c.coeff j * d.coeff k := by
  have id : a * b = c * d := Polynomial.eq_of_infinite_eval_eq _ _ (many.mono (by
    intro t ht
    simpa only [Set.mem_ofPred_eq, eval_mul] using hz t ht))
  simpa only [coeff_mul_add_eq_of_natDegree_le ha hb, coeff_mul_add_eq_of_natDegree_le hc hd]
    using congrArg (fun q : ℝ[X] => q.coeff (j+k)) id

/-- A relativistic susceptibility lower bound that only uses the measured
kinetic-energy moment. The mass-scaled variable is x=K/(mc²). -/
theorem inverse_gamma_cube {x : ℝ} (hx : 0 ≤ x) : 1 - 3*x ≤ 1/(1+x)^3 := by
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith only [sq_nonneg x, mul_nonneg hx (sq_nonneg x), sq_nonneg (x^2)]

theorem cold_curvature_scale :
    (3.17e25 : ℝ) <
      (1 - 3 * 300 / 510000) * 1e22 * (1.602e-19)^2 / (9.11e-31 * 8.855e-12) := by
  norm_num

/-- If the current responds positively to the electric field at launch,
an initially nonzero inductive mode cannot have zero electric curvature. -/
theorem kinetic_curvature {stored curvature curlEnergy current ε lower : ℝ}
    (ep : 0 < ε) (curl : 0 ≤ curlEnergy) (occupied : 0 < stored)
    (scale : 0 < lower) (susceptibility : ε * lower * stored ≤ current)
    (maxwell : ε * curvature = -curlEnergy - current) :
    curvature ≤ -lower * stored ∧ curvature < 0 := by
  have h : ε * curvature ≤ ε * (-lower * stored) := by linarith
  have cmp := (mul_le_mul_iff_right₀ ep).mp h
  constructor
  · exact cmp
  · exact cmp.trans_lt (by linarith only [mul_pos scale occupied])

end PlasmaLean.Design.DynamicPressureSupport
