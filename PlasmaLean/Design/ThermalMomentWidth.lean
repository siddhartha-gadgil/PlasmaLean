/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.GyrotropicPressureSupport
import Mathlib.Tactic

/-! # Width and incident-energy requirements of a thermal current layer

The stationary moment equations are those of `GyrotropicPressureSupport`.
This module treats measured trace balance, positive transverse pressure,
two-end control with residuals, and a gross incident-energy spectrum at the wall.
-/

public section
noncomputable section

namespace PlasmaLean.Design.ThermalMomentWidth

open MeasureTheory Set

/-- For a positive two-dimensional stress with trace twice the normal
pressure, its trace-free part has operator norm at most that pressure. -/
theorem transverse_bound {p a b : ℝ} (positiveDet : 0 ≤ (p + a) * (p - a) - b ^ 2)
    (u v : ℝ) :
    (a * u + b * v) ^ 2 + (b * u - a * v) ^ 2 ≤ p ^ 2 * (u ^ 2 + v ^ 2) := by
  nlinarith only [mul_nonneg positiveDet (add_nonneg (sq_nonneg u) (sq_nonneg v))]

/-- A bound from each end reduces the integrated triangular stress error
by a factor of two. The two residuals in the third moment may be measured
separately over the two halves of magnetic arclength. -/
theorem two_end_budget {w g : ℝ → ℝ} {S left right stress rLeft rRight drift : ℝ}
    (pos : 0 ≤ S)
    (lInt : IntervalIntegrable g volume 0 (S / 2))
    (rInt : IntervalIntegrable g volume (S / 2) S)
    (leftCap : ∀ s ∈ Icc 0 (S / 2), g s ≤ left + rLeft + stress * s)
    (rightCap : ∀ s ∈ Icc (S / 2) S, g s ≤ right + rRight + stress * (S - s))
    (physical : |w S - w 0| ≤ drift + ∫ s in (0 : ℝ)..S, g s) :
    |w S - w 0| ≤ drift + S / 2 * (left + right + rLeft + rRight) + stress * S ^ 2 / 4 := by
  have a := intervalIntegral.integral_mono_on (show 0 ≤ S / 2 by linarith) lInt
    (Continuous.intervalIntegrable (by fun_prop) _ _) leftCap
  have b := intervalIntegral.integral_mono_on (show S / 2 ≤ S by linarith) rInt
    (Continuous.intervalIntegrable (by fun_prop) _ _) rightCap
  rw [← intervalIntegral.integral_add_adjacent_intervals lInt rInt] at physical
  have ints (lo hi v m : ℝ) :
      (∫ s in lo..hi, v + m * s) = (hi - lo) * v + m * (hi ^ 2 - lo ^ 2) / 2 := by
    rw [intervalIntegral.integral_add (intervalIntegrable_const) (Continuous.intervalIntegrable
        (by fun_prop) _ _), intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        integral_id, smul_eq_mul]
    ring
  rw [ints] at a
  have rewriteRight : (fun s : ℝ => right + rRight + stress * (S - s)) =
      (fun s : ℝ => right + rRight + stress * S + (-stress) * s) := by funext s; ring
  rw [rewriteRight, ints] at b
  linarith only [physical, a, b]

/-- A species-resolved ceiling on incident energy and physical mass bounds
the two rigidity factors in the wall moment. Energies are given in eV for
a singly charged species and rigidity in tesla metres. -/
theorem sub_GeV_rigidity {r k massEV c : ℝ} (positive : 0 ≤ r) (energy : 0 ≤ k)
    (mass : 0 ≤ massEV) (cap : k ≤ 1e9) (massCap : massEV ≤ 2.82e9) (speed : 2.99e8 ≤ c)
    (shell : (r * c) ^ 2 = k * (k + 2 * massEV)) :
    r < 9 ∧ (2 * massEV + k) / c ^ 2 < 7.45e-8 := by
  have cs : (2.99e8 : ℝ) ^ 2 ≤ c ^ 2 := (sq_le_sq₀ (by norm_num) (by linarith)).mpr speed
  have prod := mul_le_mul cap (show k + 2 * massEV ≤ 1e9 + 2 * 2.82e9 by linarith)
    (by linarith : 0 ≤ k + 2 * massEV) (by norm_num : (0 : ℝ) ≤ 1e9)
  refine ⟨?_, (div_lt_iff₀ (by positivity)).mpr (by linarith only [cap, massCap, cs])⟩
  by_contra! large
  have z := mul_le_mul large speed (by norm_num : (0 : ℝ) ≤ 2.99e8) positive
  nlinarith only [prod, shell, (sq_le_sq₀ (by norm_num) (mul_nonneg positive (by linarith))).mpr z]

/-- Under a 600 W/m² gross cap these are the maximum contributions of
the entire sub-GeV incident spectrum to the two wall moments. -/
theorem wall_band {power fourth third : ℝ} (cap : power ≤ 600)
    (w : fourth ≤ 2 / 3 * power * 9 * 7.45e-8)
    (m : third ≤ power * 7.45e-8) :
    fourth < 0.00027 ∧ third < 4.5e-5 := ⟨by linarith, by linarith⟩

/-- The hot D/T rest masses alone suffice at 15 keV. -/
theorem hot_stock {fourth massSum : ℝ} (masses : 8.3e-27 ≤ massSum)
    (stock : 5e19 * 15000 ^ 2 * massSum ≤ fourth) : 93 < fourth := by linarith

/-- The nominal normal momentum integral gives a simultaneous bound on
pressure and field throughout a scalar-balanced slab. -/
theorem static_caps {pressure B C μ : ℝ} (perm : 0 < μ) (pos : 0 ≤ pressure)
    (total : pressure + B ^ 2 / (2 * μ) = C) :
    pressure ≤ C ∧ B ^ 2 ≤ 2 * μ * C := by
  constructor
  · linarith only [total, div_nonneg (sq_nonneg B) (by linarith : 0 ≤ 2 * μ)]
  · obtain h : B ^ 2 / (2 * μ) ≤ C := by linarith
    linarith only [(div_le_iff₀ (by linarith : 0 < 2 * μ)).mp h]

/-- The gross cap, a measured fourth-moment contrast, and trace equilibrium
rule out a 1.1-mm layer even allowing a fully anisotropic transverse stress. -/
theorem minimum_width {width path gap : ℝ} (spos : 0 ≤ path)
    (field : path ≤ 5.14 * width) (contrast : 90 < gap)
    (balance : gap ≤ path / 2 * 4.5e-5 + 1.05e7 * path ^ 2 / 4) :
    0.0011 < width := by
  by_contra! small
  have bound : path ≤ 5.14 * 0.0011 := by linarith only [field, small]
  nlinarith only [balance, contrast, bound,
    (sq_le_sq₀ spos (by norm_num : (0 : ℝ) ≤ 5.14 * 0.0011)).mpr bound]

/-- A gyrotropic screen with a fully isotropic hot reservoir has constant
fourth moment. The two-TeV portion of a 600 W/m² incident spectrum can
account for less than 61, leaving a definite high-energy moment. -/
theorem wall_tail_required {hot cool low tail power : ℝ}
    (high : 93 < hot) (transfer : cool = hot) (split : cool = low + tail)
    (cap : power ≤ 600) (band : low ≤ 2 / 3 * power * 6710 * 2.25e-5) : 32 < tail := by
  linarith

end PlasmaLean.Design.ThermalMomentWidth
