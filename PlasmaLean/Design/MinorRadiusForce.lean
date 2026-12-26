/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.ReactingTraceArc
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# Force measured across a round toroidal shell

In the orthonormal minor-radial, meridional and azimuthal frame the derivative
of the test field eᵣ/J, times the volume Jacobian J, splits into two contractions.
The probe isolates the pressure change between its two cuts. The resulting
force bound is normalized by the minor length of the vessel.
-/

public section
noncomputable section

namespace PlasmaLean.Design.MinorRadiusForce

open MeasureTheory Set
open scoped InnerProductSpace

/-- Physical vectors in the moving orthonormal toroidal frame. -/
abbrev Frame := EuclideanSpace ℝ (Fin 3)

/-- Part of the scaled derivative arising from the radial and poloidal coordinates. -/
def minorPart (v : Frame) : Frame := WithLp.toLp 2 ![-v 0, v 1, 0]

/-- Part of the scaled derivative arising from the major circle. -/
def majorPart (c s : ℝ) (v : Frame) : Frame := WithLp.toLp 2 ![-c * v 0 + s * v 1, 0, c * v 2]

/-- The actual moving-frame matrix for J ∇(eᵣ/J), with Q the cylindrical radius. -/
def probeDerivative (r Q c s : ℝ) (v : Frame) : Frame :=
  r⁻¹ • minorPart v + Q⁻¹ • majorPart c s v

/-- Radial and meridional derivatives of the reciprocal Euclidean volume
Jacobian. Division by r converts the second derivative to physical distance. -/
theorem inverse_jacobian_derivatives {r R θ : ℝ} (radial : 0 < r)
    (cylindrical : 0 < R + r * Real.cos θ) :
    HasDerivAt (fun u : ℝ => (u * (R + u * Real.cos θ))⁻¹)
      ((-(1 / r) - Real.cos θ / (R + r * Real.cos θ)) / (r * (R + r * Real.cos θ))) r ∧
    HasDerivAt (fun u : ℝ => (r * (R + r * Real.cos u))⁻¹)
      (Real.sin θ / (R + r * Real.cos θ) ^ 2) θ := by
  have nz := (mul_pos radial cylindrical).ne'
  constructor
  · have h := ((hasDerivAt_id' r).mul
        ((hasDerivAt_id' r).mul_const (Real.cos θ) |>.const_add R)).inv nz
    apply h.congr_deriv
    change -(1 * (R + r * Real.cos θ) + r * (1 * Real.cos θ)) /
      (r * (R + r * Real.cos θ)) ^ 2 = _
    field_simp [radial.ne', cylindrical.ne']
    ring
  · have h := (((Real.hasDerivAt_cos θ).const_mul r |>.const_add R).const_mul r).inv nz
    apply h.congr_deriv
    change -(r * (r * -Real.sin θ)) / (r * (R + r * Real.cos θ)) ^ 2 = _
    field_simp [radial.ne', cylindrical.ne']

/-- The three diagonal entries give zero divergence. -/
theorem trace_free (r Q c : ℝ) :
    (-(1 / r) - c / Q) + 1 / r + c / Q = 0 := by ring

/-- Both geometric parts are contractions in the physical Euclidean metric. -/
theorem frame_contractions (v : Frame) {c s : ℝ} (circle : c ^ 2 + s ^ 2 = 1) :
    ‖minorPart v‖ ≤ ‖v‖ ∧ ‖majorPart c s v‖ ≤ ‖v‖ := by
  constructor
  · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, minorPart] using sq_nonneg (v 2)
  · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    change (-c * v 0 + s * v 1) ^ 2 + 0 ^ 2 + (c * v 2) ^ 2 ≤ (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2
    have h₀ := congrArg (fun a : ℝ => a * (v 0) ^ 2) circle
    have h₁ := congrArg (fun a : ℝ => a * (v 1) ^ 2) circle
    have h₂ := congrArg (fun a : ℝ => a * (v 2) ^ 2) circle
    nlinarith only [h₀, h₁, h₂, sq_nonneg (s * v 0 + c * v 1), sq_nonneg (s * v 2)]

/-- The major-radius correction is bounded by the minor-radius term when Q ≥ r. -/
theorem probe_bound (v : Frame) {r Q c s : ℝ} (pos : 0 < r) (major : r ≤ Q)
    (circle : c ^ 2 + s ^ 2 = 1) : ‖probeDerivative r Q c s v‖ ≤ (2 / r) * ‖v‖ := by
  obtain ⟨h₁, h₂⟩ := frame_contractions v circle
  have hQ := lt_of_lt_of_le pos major
  have hinv : Q⁻¹ ≤ r⁻¹ := inv_anti₀ pos major
  calc
    _ ≤ ‖r⁻¹ • minorPart v‖ + ‖Q⁻¹ • majorPart c s v‖ := norm_add_le _ _
    _ = r⁻¹ * ‖minorPart v‖ + Q⁻¹ * ‖majorPart c s v‖ := by
      simp [norm_smul, Real.norm_eq_abs, abs_of_pos, pos, hQ]
    _ ≤ r⁻¹ * ‖v‖ + r⁻¹ * ‖v‖ := by
      exact add_le_add (mul_le_mul_of_nonneg_left h₁ (inv_pos.mpr pos).le)
        (mul_le_mul hinv h₂ (norm_nonneg _) (inv_pos.mpr pos).le)
    _ = _ := by ring

/-- The magnetic dyad difference pairs with the nonsymmetric test derivative
in two terms, each involving the small field difference. -/
theorem dyad_bound (B H : Frame) {r Q c s : ℝ} (pos : 0 < r) (major : r ≤ Q)
    (circle : c ^ 2 + s ^ 2 = 1) :
    |⟪B, probeDerivative r Q c s B⟫_ℝ - ⟪H, probeDerivative r Q c s H⟫_ℝ| ≤
      (2 / r) * (‖B‖ + ‖H‖) * ‖B - H‖ := by
  let A := probeDerivative r Q c s
  have linear : A (B - H) = A B - A H := by
    ext i
    fin_cases i <;> simp [A, probeDerivative, minorPart, majorPart] <;> ring
  have split : ⟪B, A B⟫_ℝ - ⟪H, A H⟫_ℝ =
      ⟪B - H, A B⟫_ℝ + ⟪H, A (B - H)⟫_ℝ := by
    rw [linear, inner_sub_left, inner_sub_right]; ring
  change |⟪B, A B⟫_ℝ - ⟪H, A H⟫_ℝ| ≤ _
  rw [split]
  calc
    _ ≤ |⟪B - H, A B⟫_ℝ| + |⟪H, A (B - H)⟫_ℝ| := abs_add_le _ _
    _ ≤ ‖B - H‖ * ‖A B‖ + ‖H‖ * ‖A (B - H)‖ :=
      add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ ‖B - H‖ * ((2 / r) * ‖B‖) + ‖H‖ * ((2 / r) * ‖B - H‖) :=
      add_le_add (mul_le_mul_of_nonneg_left (probe_bound B pos major circle) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (probe_bound (B - H) pos major circle) (norm_nonneg _))
    _ = _ := by ring

/-- Integrate the shell identity after angular averaging. The boundary
traction difference determines the net radial force up to the signed
pairing of the magnetic stress with the derivative of the dual probe. -/
theorem radial_shell_identity {a b : ℝ} {traction force bending : ℝ → ℝ}
    (derivative : ∀ x ∈ uIcc a b, HasDerivAt traction (force x + bending x) x)
    (hf : IntervalIntegrable force volume a b) (hm : IntervalIntegrable bending volume a b) :
    (∫ x in a..b, force x) = traction b - traction a - ∫ x in a..b, bending x := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt derivative (hf.add hm)
  rw [intervalIntegral.integral_add hf hm] at h
  linarith

/-- A pressure gap persists as a lower force bound even when the pressure
profile reverses sign inside the annulus. The force bound is pointwise. -/
theorem integrated_force_bound {a b gap error cap : ℝ} {force : ℝ → ℝ} (order : a ≤ b)
    (hf : IntervalIntegrable force volume a b) (pointwise : ∀ x ∈ Icc a b, force x ≤ cap)
    (tested : gap - error ≤ ∫ x in a..b, force x) : gap - error ≤ (b - a) * cap := by
  have h := intervalIntegral.integral_mono_on order hf (intervalIntegrable_const) pointwise
  simpa [intervalIntegral.integral_const, smul_eq_mul] using tested.trans h

/-- Any upper bounds on the signed radial force and magnetic bending in
a shell bound the measured difference of its boundary tractions. -/
theorem shell_traction_budget {a b forceCap bendingCap : ℝ} {traction force bending : ℝ → ℝ}
    (order : a ≤ b)
    (derivative : ∀ x ∈ uIcc a b, HasDerivAt traction (force x + bending x) x)
    (hf : IntervalIntegrable force volume a b) (hm : IntervalIntegrable bending volume a b)
    (pointwise : ∀ x ∈ Icc a b, force x ≤ forceCap ∧ bending x ≤ bendingCap) :
    traction b - traction a ≤ (b - a) * (forceCap + bendingCap) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt derivative (hf.add hm)
  have bound := intervalIntegral.integral_mono_on order (hf.add hm)
    (intervalIntegrable_const (c := forceCap + bendingCap))
    (fun x hx => add_le_add (pointwise x hx).1 (pointwise x hx).2)
  rw [← h]
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_add] using bound

/-- Magnetic error on the chosen shell in pascals, per unit time weight.
The permeability is conservatively bounded below by 1.25 × 10⁻⁶ H/m. -/
theorem magnetic_error (w : ℝ) (nonneg : 0 ≤ w) (cap : w ≤ 1) {δ : ℝ}
    (close : 0 ≤ δ ∧ δ ≤ 0.000001 * w) :
    (2 * 0.0082 / 0.6519) * (12 + δ) * δ / 0.00000125 ≤ 0.25 * w := by
  have δcap : δ ≤ 0.000001 := by linarith
  have p := mul_le_mul (show 12 + δ ≤ 12.000001 by linarith) close.2 close.1 (by norm_num)
  let coeff : ℝ := (2 * 0.0082 / 0.6519) / 0.00000125
  calc
    _ = coeff * ((12 + δ) * δ) := by dsimp [coeff]; ring
    _ ≤ coeff * (12.000001 * (0.000001 * w)) :=
      mul_le_mul_of_nonneg_left p (by norm_num [coeff])
    _ = (coeff * 12.000001 * 0.000001) * w := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num [coeff]) nonneg

/-- Gate and prefix force floors use the minor length unit in metres.
The quantity F can be the supremum of the signed radial force density. -/
theorem thermal_force_floor {length F gap error t : ℝ}
    (probe : gap - error ≤ 0.0082 * length * F) :
    (516 < gap → error ≤ 0.25 → 62800 < length * F) ∧
    (0 < t → 320 * t ≤ gap → error ≤ 0.25 * t → 38990 * t < length * F) := by
  constructor <;> intros <;> linarith

/-- Combine the verified N-346 event-to-pressure estimate with the measured
radial traction identity on the two protected cuts. Every upper bound on
the angular mean radial force must exceed the stated minor-length floor. -/
theorem measured_gate_force {a b length events cap bendingCap : ℝ}
    {traction force bending : ℝ → ℝ} (order : a ≤ b) (width : b - a = 0.0082 * length)
    (burn : 0.0121 ≤ events)
    (parents : 5e19 * events * 15.9984 * 1.602176634e-16 ≤ 3 * (traction b - traction a))
    (derivative : ∀ x ∈ uIcc a b, HasDerivAt traction (force x + bending x) x)
    (hf : IntervalIntegrable force volume a b) (hm : IntervalIntegrable bending volume a b)
    (pointwise : ∀ x ∈ Icc a b, force x ≤ cap ∧ bending x ≤ bendingCap)
    (magnetic : (b - a) * bendingCap ≤ 0.25) : 62800 < length * cap := by
  have deficit := (ReactingTraceArc.thermal_depletion parents).1 burn
  have total := shell_traction_budget order derivative hf hm pointwise
  rw [mul_add] at total
  have tested : traction b - traction a - 0.25 ≤ 0.0082 * length * cap := by
    rw [← width]
    linarith only [total, magnetic]
  exact (thermal_force_floor (t := 0) tested).1 deficit le_rfl

/-- Including the retained charged ash reverses the force sign, and its
larger pressure gap gives a separate lower bound on the inward component. -/
theorem charged_force_floor {length inward gap error events : ℝ}
    (debit : 5e19 * events * 600 * 1.602176634e-16 ≤ gap) (burn : 0.0121 ≤ events)
    (probe : gap - error ≤ 0.0082 * length * inward) (negligible : error ≤ 0.25) :
    7080000 < length * inward := by linarith

/-- Time averaging the signed probe preserves the obstruction even when
the spatial maximizing point changes during the pulse. -/
theorem averaged_force_probe {u v : ℝ} {probe : ℝ → ℝ} (positive : u < v)
    (finite : IntervalIntegrable probe volume u v)
    (lower : ∀ t ∈ Icc u v, 319.75 * t ≤ probe t) :
    319.75 * (u + v) / 2 ≤ (∫ t in u..v, probe t) / (v - u) := by
  have h := intervalIntegral.integral_mono_on positive.le
    ((continuous_const.mul continuous_id).intervalIntegrable u v) finite lower
  change (∫ t in u..v, (319.75 : ℝ) * t) ≤ _ at h
  rw [intervalIntegral.integral_const_mul, integral_id] at h
  apply (le_div_iff₀ (sub_pos.mpr positive)).mpr
  nlinarith only [h]

end PlasmaLean.Design.MinorRadiusForce
