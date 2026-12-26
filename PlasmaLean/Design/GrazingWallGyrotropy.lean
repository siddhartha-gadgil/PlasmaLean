/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.GyrotropicWallCompatibility
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Gyrotropy of the grazing kinetic trace

N-354 separates transport on the two tangent directions at each fixed
pitch. The remaining wall equation is differentiated across harmonic
potential levels. Its geometric Wronskian detects an original helical mode.
-/

public section
noncomputable section
namespace PlasmaLean.Design.GrazingWallGyrotropy
open MeasureTheory Set

/-- The two tangent directions at the same pitch isolate the transverse
transport and the time / longitudinal equation. -/
theorem grazing_directions {u D T s B U slope κ q r : ℝ} (hu : u ≠ 0)
    (shell : u ^ 2 = r ^ 2 - s ^ 2)
    (plus : D * T + s * B + u * U + slope * (s * u * κ + u ^ 2 * q) = 0)
    (minus : D * T + s * B - u * U + slope * (-(s * u * κ) + u ^ 2 * q) = 0) :
    U + s * κ * slope = 0 ∧ D * T + s * B + (r ^ 2 - s ^ 2) * q * slope = 0 := by
  constructor
  · have prod : u * (U + s * κ * slope) = 0 := by linarith
    exact (mul_eq_zero.mp prod).resolve_left hu
  · rw [← shell]
    linarith

/-- Pulling pitch back by s = z S cancels its transverse drift. -/
theorem transverse_pullback {s z S Sθ κ derivative slope : ℝ} (hS : S ≠ 0)
    (pitch : s = z * S) (curvature : κ = Sθ / S)
    (transport : derivative + s * κ * slope = 0) :
    derivative + z * Sθ * slope = 0 := by
  rw [pitch, curvature] at transport
  field_simp [hS] at transport
  linarith

/-- Under the wall-potential and pitch change the longitudinal equation
has three scalar coefficients in the transverse coordinate. -/
theorem longitudinal_pullback (D T z S r q Sb Gφ Gz : ℝ) (hS : S ≠ 0) :
    D * T + (z * S) * (S * Gφ - (z / S) * Sb * Gz) +
        (r ^ 2 - (z * S) ^ 2) * q * (Gz / S) =
      D * T + z * S ^ 2 * Gφ + (r ^ 2 * q / S - z ^ 2 * (Sb + S * q)) * Gz := by
  field_simp
  ring

/-- Differentiating the trace equation twice along a fixed potential level
removes its constant part. A nonzero determinant kills all three derivatives. -/
theorem wronskian_rigidity {z D T Gφ Gz V A V₁ A₁ V₂ A₂ : ℝ}
    (hz : z ≠ 0) (hD : D ≠ 0) (transverse : V₁ * A₂ - V₂ * A₁ ≠ 0)
    (value : D * T + z * V * Gφ + A * Gz = 0)
    (first : z * V₁ * Gφ + A₁ * Gz = 0)
    (second : z * V₂ * Gφ + A₂ * Gz = 0) :
    T = 0 ∧ Gφ = 0 ∧ Gz = 0 := by
  have p : z * Gφ * (V₁ * A₂ - V₂ * A₁) = 0 := by
    linear_combination A₂ * first - A₁ * second
  have gφ := (mul_eq_zero.mp ((mul_eq_zero.mp p).resolve_right transverse)).resolve_left hz
  have q : Gz * (V₁ * A₂ - V₂ * A₁) = 0 := by
    linear_combination V₁ * second - V₂ * first
  have gz := (mul_eq_zero.mp q).resolve_right transverse
  rw [gφ, gz] at value
  exact ⟨(mul_eq_zero.mp (by simpa using value : D * T = 0)).resolve_left hD, gφ, gz⟩

/-- At unit normalized field the radial diagnostic eliminates the wall
divergence to first order. This choice of test pitch is purely geometric. -/
theorem endpoint_coefficient (r S q Sb : ℝ) (hS : S ≠ 0) :
    r ^ 2 * q / S - r ^ 2 * (Sb + S * q) = -r ^ 2 * Sb +
      r ^ 2 * (1 - S ^ 2) * q / S := by
  field_simp
  ring

/-- The Wronskian diagonal of a single helical mode is independent of
phase and has one sign for all modes of the original packet. -/
theorem helical_wronskian (j n a r x : ℝ) :
    ((-j) * (-2*n*a) * Real.sin x) * ((-j^2) * (r^2*n^2*a) * Real.sin x) -
    ((-j^2) * (-2*n*a) * Real.cos x) * (j * (r^2*n^2*a) * Real.cos x) =
    -2 * r^2 * j^3 * n^3 * a^2 := by
  linear_combination (-2 * r^2 * j^3 * n^3 * a^2) * Real.sin_sq_add_cos_sq x

/-- The diagonal sum after Fourier orthogonality is strictly negative as
soon as one packet coefficient is nonzero. -/
theorem helical_mean_negative {I : Type*} (packet : Finset I)
    {j n a : I → ℝ} {r : ℝ} (hr : 0 < r)
    (hj : ∀ i ∈ packet, 0 < j i) (hn : ∀ i ∈ packet, 0 < n i)
    (nonempty : ∃ i ∈ packet, a i ≠ 0) :
    (∑ i ∈ packet, -2 * r ^ 2 * j i ^ 3 * n i ^ 3 * a i ^ 2) < 0 := by
  apply Finset.sum_neg'
  · intro i hi
    have bound : 0 ≤ 2 * r ^ 2 * j i ^ 3 * n i ^ 3 * a i ^ 2 := by
      have jpos := hj i hi
      have npos := hn i hi
      positivity
    linarith
  · obtain ⟨i, hi, ha⟩ := nonempty
    refine ⟨i, hi, ?_⟩
    have bound : 0 < 2 * r ^ 2 * j i ^ 3 * n i ^ 3 * a i ^ 2 := by
      have jpos := hj i hi
      have npos := hn i hi
      have sqpos : 0 < a i ^ 2 := sq_pos_of_ne_zero ha
      positivity
    linarith

/-- Full momentum reversal anticommutes with geodesic differentiation.
Subtracting the reversed kinetic equation evolves the odd trace with the
geodesic derivative of the even trace. -/
theorem odd_trace_rate {D ft ftRev L LRev C CRev : ℝ} (hD : D ≠ 0)
    (atP : D * ft + L = D * C) (atRev : D * ftRev - LRev = D * CRev) :
    (ft - ftRev) / 2 = (C - CRev) / 2 - (L + LRev) / (2 * D) := by
  field_simp
  linarith

/-- Endpoint matching against the time-integrated odd grazing source makes
the mean geodesic derivative of the even trace zero. Transport here is
divided by the shell's constant relativistic inertia. -/
theorem matched_odd_gate {a b : ℝ} {odd source transport : ℝ → ℝ}
    (cs : IntervalIntegrable source volume a b) (ct : IntervalIntegrable transport volume a b)
    (eqn : ∀ t ∈ uIcc a b, HasDerivAt odd (source t - transport t) t)
    (endpoints : odd b - odd a = ∫ t in a..b, source t) :
    (∫ t in a..b, transport t) = 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt eqn (cs.sub ct)
  rw [intervalIntegral.integral_sub cs ct, endpoints] at h
  linarith

end PlasmaLean.Design.GrazingWallGyrotropy
