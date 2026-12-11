/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.ShapedWallSize
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Local coil resources for the repeated shaped-wall guide

The geometric and magnetostatic reductions appear in N-374. This module
checks the winding arithmetic, the finite sample obstruction and the
dimensional consequences of the Biot–Savart kernel estimate.
-/

public section

namespace PlasmaLean.Design.RepeatedWallCoils

open MeasureTheory

/-- The lifted meridional angle on a stabilizer-invariant filament changes
by the same integer number of turns on each quotient circuit. -/
theorem repeated_winding (h : ℕ) (lift : ℕ → ℤ) (step : ℤ)
    (quotient : ∀ k < h, lift (k + 1) = lift k + step) :
    lift h - lift 0 = (h : ℤ) * step := by
  suffices ∀ k ≤ h, lift k = lift 0 + (k : ℤ) * step by linarith [this h le_rfl]
  intro k bound
  induction k with
  | zero => simp
  | succ k ih =>
    rw [quotient k (by omega), ih (by omega)]
    push_cast
    ring

/-- A nonzero linking orbit contains at least the symmetry order in
absolute winding turns, even when an individual cable is multiply linked. -/
theorem turns_per_orbit {N orbit stabilizer winding : ℕ}
    (action : orbit * stabilizer = N) (linked : 0 < winding)
    (factor : stabilizer ∣ winding) : N ≤ orbit * winding := by
  rw [← action]
  exact Nat.mul_le_mul_left orbit (Nat.le_of_dvd linked factor)

/-- Exact realization by circuits in distinct rotational positions for
one linked orbit imports the original wall's certified repeat floor. -/
theorem local_filament_count {ε h k : ℝ} (hε : 0 < ε) (hh : h ≤ 110664958)
    (hk : k ≤ -140657966128602994357) (wall : 0 ≤ 1 + ε * h + ε ^ 2 * k)
    {wires : ℕ} (orbit : ⌈(1 / 2 ^ 37 : ℝ) / ε ^ 2⌉₊ ≤ wires) :
    1013916310 ≤ wires := (ShapedWallSize.nominal_point_repeats hε hh hk wall).trans orbit

/-- Some of the equispaced probes sees no source representative within
its open ball. The argument is valid in any metric space. -/
theorem distant_probe {E I J : Type*} [PseudoMetricSpace E] [Fintype I] [Fintype J]
    (probe : I → E) (source : J → E) (r : ℝ)
    (more : Fintype.card J < Fintype.card I)
    (separated : ∀ i j, i ≠ j → 2 * r ≤ dist (probe i) (probe j)) :
    ∃ i, ∀ j, r ≤ dist (probe i) (source j) := by
  by_contra! h
  choose f near using h
  obtain ⟨i, k, diff, same⟩ := Fintype.exists_ne_map_eq_of_card_lt f more
  have bound := dist_triangle (probe i) (source (f i)) (probe k)
  have other := near k
  rw [← same] at other
  rw [dist_comm (source (f i)) (probe k)] at bound
  linarith [separated i k diff, near i]

/-- The smallest gap in cell units after spreading 71 probes over the full
device is at least the displayed fraction of all repeats. -/
theorem probe_cell_gap (N : ℕ) (many : 50481 ≤ N) : 10 * N ≤ 711 * (N / 71) := by
  omega

/-- Probes in those cells have half-chord exceeding `0.044 R`, even when
71 does not divide the number of repeats. -/
theorem polygon_half_chord : (0.044 : ℝ) < Real.sin (10 * Real.pi / 711) := by
  have xlo : (0.04416 : ℝ) < 10 * Real.pi / 711 := by linarith [Real.pi_gt_d4]
  have xhi : 10 * Real.pi / 711 < 0.045 := by linarith [Real.pi_lt_d4]
  have cube := pow_le_pow_left₀ (by linarith : 0 ≤ 10 * Real.pi / 711) xhi.le 3
  linarith [Real.sin_gt_sub_cube (show 0 < 10 * Real.pi / 711 by positivity)]

/-- A linked invariant source has two points separated in laboratory
azimuth by at least 120 degrees. The squared chord exceeds (1.732 R)². -/
theorem invariant_diameter {R radius cosine diameter : ℝ} (hR : 0 < R)
    (outside : R ≤ radius) (separated : cosine ≤ -1 / 2)
    (size : 0 ≤ diameter) (chord : 2 * radius ^ 2 * (1 - cosine) ≤ diameter ^ 2) :
    1.732 * R < diameter := by
  have product := mul_le_mul_of_nonneg_left (show 1.5 ≤ 1 - cosine by linarith)
    (show 0 ≤ 2 * radius ^ 2 by positivity)
  have comparison := pow_le_pow_left₀ hR.le outside 2
  by_contra! h
  have square := pow_le_pow_left₀ size h 2
  nlinarith [sq_pos_of_pos hR]

/-- For one package, subtract the field integrand obtained by freezing
the kernel at a representative. Closure gives it integral zero. The
remaining pointwise kernel error is integrated against the total current
variation; this also applies to volume sources. -/
theorem closed_package_integral {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure X) [IsFiniteMeasure μ]
    (field frozen : X → E) (hf : Integrable field μ) (hc : Integrable frozen μ)
    (closed : (∫ x, frozen x ∂μ) = 0) (C : ℝ)
    (bound : ∀ᵐ x ∂μ, ‖field x - frozen x‖ ≤ C) :
    ‖∫ x, field x ∂μ‖ ≤ C * μ.real Set.univ := by
  calc
    ‖∫ x, field x ∂μ‖ = ‖∫ x, field x - frozen x ∂μ‖ := by
      rw [integral_sub hf hc, closed, sub_zero]
    _ ≤ ∫ x, ‖field x - frozen x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : X, C ∂μ := integral_mono_ae (hf.sub hc).norm (integrable_const C) bound
    _ = _ := by simp [mul_comm]

/-- Current–length lower bound from a closed-current package kernel
estimate and a measured vector-field tolerance at every sample. -/
theorem current_length_required {d D pref total target error measured : ℝ}
    (hd : 0 < d) (tol : target - error ≤ measured)
    (dipole : measured ≤ pref * (2 * D) * total / d ^ 3) :
    (target - error) * d ^ 3 ≤ pref * (2 * D) * total :=
  (le_div_iff₀ (pow_pos hd 3)).mp (tol.trans dipole)

/-- Conversion to engineering units with conservative vacuum permeability
and a package diameter at most one kilometre. -/
theorem fixed_size_budget {d total : ℝ} (far : 178000000 ≤ d)
    (kernel : 4.9 * d ^ 3 ≤ (1.00001e-7 : ℝ) * 2000 * total) :
    (1.38e29 : ℝ) < total := by
  have cube := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 178000000) far 3
  linarith

/-- Same source classes at the geometric 4×10¹⁰ m minor-length threshold
of the protected pulse realization. -/
theorem protected_size_budget {d total : ℝ} (far : 6.16e22 ≤ d)
    (kernel : 4.9 * d ^ 3 ≤ (1.00001e-7 : ℝ) * 2000 * total) :
    (5.72e72 : ℝ) < total := by
  have cube := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6.16e22) far 3
  linarith

end PlasmaLean.Design.RepeatedWallCoils
