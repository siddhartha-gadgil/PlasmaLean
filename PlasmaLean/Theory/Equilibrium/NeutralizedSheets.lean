/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Pressure and wall response for a pair of opposing current sheets

Inside and outside the two sheets the guide is purely axial, with equal strength.
In the annulus the field is purely azimuthal, of strength K/r. Pressure and permeability
are in physical units. The formulas use circular reference radii, held fixed when
prescribing the pressure and magnetic periods of an eccentric continuation.
-/

public section
namespace PlasmaLean.Equilibrium.NeutralizedSheets

/-- Eliminating the two equal and opposite sheet currents from the pressure law.
I is the signed current in the inner sheet. The net current beyond both sheets is zero. -/
theorem core_pressure_current {μ a b K I p : ℝ} (hμ : 0 < μ) (ha : 0 < a) (hb : 0 < b)
    (hpressure : 2 * μ * p = (K / a) ^ 2 - (K / b) ^ 2)
    (hcurrent : μ * I = 2 * Real.pi * K) :
    8 * Real.pi ^ 2 * a ^ 2 * b ^ 2 * p = μ * I ^ 2 * (b ^ 2 - a ^ 2) := by
  field_simp [ha.ne', hb.ne'] at hpressure
  have hs := congrArg (fun x : ℝ => x ^ 2) hcurrent
  apply mul_left_cancel₀ hμ.ne'
  linear_combination 4 * Real.pi ^ 2 * hpressure - (b ^ 2 - a ^ 2) * hs

/-- This bound screens an individual current limit, even when opposite sheet currents
cancel through the full device cross-section. -/
theorem excludes_core_pressure {μ a b I p cap floor : ℝ}
    (hμ : 0 < μ) (ha : 0 < a) (hlab : a < b) (hcap : |I| ≤ cap) (hp : floor ≤ p)
    (hcurrent : μ * cap ^ 2 * (b ^ 2 - a ^ 2) <
      8 * Real.pi ^ 2 * a ^ 2 * b ^ 2 * floor) :
    8 * Real.pi ^ 2 * a ^ 2 * b ^ 2 * p ≠ μ * I ^ 2 * (b ^ 2 - a ^ 2) := by
  have hdiff : 0 ≤ b ^ 2 - a ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ ha.le hlab.le 2)
  have hi := pow_le_pow_left₀ (abs_nonneg I) hcap 2
  rw [sq_abs] at hi
  have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi hμ.le) hdiff
  have hl := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ 8 * Real.pi ^ 2 * a ^ 2 * b ^ 2 by positivity)
  linarith only [hcurrent, hu, hl]

/-- At outer vacuum gap 1/1000 of unit wall radius, the mixed annular Neumann problem
has positive translation work in each forced sector. L1,L2 are the adjacent azimuthal
Dirichlet-to-Neumann multipliers. Their estimates follow from the radial maximum principle. -/
theorem outer_translation_floor {L1 L2 w H : ℝ}
    (h1 : (999 / 1000 : ℝ) * L1 ≤ (676 + 9 / (999 / 1000 : ℝ)) / 1000)
    (h2 : (999 / 1000 : ℝ) * L2 ≤ (676 + 9 / (999 / 1000 : ℝ)) / 1000)
    (hH : H = w ^ 2 * (1 / 2 - (999 / 1000 : ℝ) * (L1 + L2) / 4))
    (hw : w ≠ 0) : 0.157 * w ^ 2 < H := by
  have hc : (0.157 : ℝ) < 1 / 2 - (999 / 1000 : ℝ) * (L1 + L2) / 4 := by
    norm_num at h1 h2 ⊢
    linarith
  rw [hH, mul_comm (0.157 : ℝ)]
  exact mul_lt_mul_of_pos_left hc (sq_pos_of_ne_zero hw)

/-- A nonnegative pressure in the intervening annulus caps the core pressure, even
when only the exactly cancelling total current is restricted. The squared guide field
and the relative thickness of the intervening annulus set the bound. -/
theorem core_pressure_thickness {μ a b K A p : ℝ} (ha : 0 < a) (hab : a < b)
    (hpressure : 2 * μ * p = (K / a) ^ 2 - (K / b) ^ 2)
    (hmiddle : (K / b) ^ 2 ≤ A ^ 2) :
    2 * μ * p * a ^ 2 ≤ A ^ 2 * (b ^ 2 - a ^ 2) := by
  have hb := ha.trans hab
  have hK : K ^ 2 ≤ A ^ 2 * b ^ 2 := by
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hb)] at hmiddle
    exact hmiddle
  field_simp [ha.ne', hb.ne'] at hpressure
  have hdiff := sub_nonneg.mpr (pow_le_pow_left₀ ha.le hab.le 2)
  have h := mul_le_mul_of_nonneg_right hK hdiff
  apply le_of_mul_le_mul_right (a := b ^ 2) _ (sq_pos_of_pos hb)
  linarith only [hpressure, h]

/-- Along the thin-middle construction K² = Λ (b-a), the numerator of the pressure
is quadratic in layer thickness. This identity remains valid after prescribing the
corresponding pressure as input to the shaped-interface solve. -/
theorem core_pressure_quadratic {μ a b K Λ p : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hpressure : 2 * μ * p = (K / a) ^ 2 - (K / b) ^ 2)
    (hscale : K ^ 2 = Λ * (b - a)) :
    2 * μ * p * a ^ 2 * b ^ 2 = Λ * (b - a) ^ 2 * (b + a) := by
  field_simp [ha.ne', hb.ne'] at hpressure
  linear_combination hpressure + (b ^ 2 - a ^ 2) * hscale

/-- At five tesla, a middle annulus of at most 1.5 percent of the core radius
cannot sustain the reference 10 keV, 10²⁰ m⁻³ equimolar pressure. -/
theorem reference_thin_layer_excluded {μ a b K p : ℝ} (ha : 0 < a) (hab : a < b)
    (hthin : b ≤ 1.015 * a) (hμ : 1.25663e-6 ≤ μ) (hp : 320435.3268 ≤ p)
    (hmiddle : (K / b) ^ 2 ≤ (5 : ℝ) ^ 2) :
    2 * μ * p ≠ (K / a) ^ 2 - (K / b) ^ 2 := by
  intro hpressure
  have ht := core_pressure_thickness ha hab hpressure hmiddle
  have hb := pow_le_pow_left₀ (ha.trans hab).le hthin 2
  have hmp := mul_le_mul hμ hp (by norm_num : 0 ≤ (320435.3268 : ℝ)) (by linarith)
  have hcost := mul_le_mul_of_nonneg_right hmp (sq_nonneg a)
  nlinarith only [ht, hb, hcost, sq_pos_of_pos ha]

/-- In units of the outer wall radius and the common guide field, with K² = 10 δ,
the core beta increases with the thickness δ at fixed outer interface radius b. -/
theorem normalized_beta_mono {b d e : ℝ} (hd : 0 ≤ d) (hde : d ≤ e) (heb : e < b) :
    10 * d * (1 / (b - d) ^ 2 - 1 / b ^ 2) ≤
      10 * e * (1 / (b - e) ^ 2 - 1 / b ^ 2) := by
  have hbd : 0 < b - d := by linarith
  have hbe : 0 < b - e := sub_pos.mpr heb
  have h1 : (b - e) ^ 2 ≤ (b - d) ^ 2 :=
    pow_le_pow_left₀ hbe.le (by linarith) 2
  have h2 : (b - d) ^ 2 ≤ b ^ 2 :=
    pow_le_pow_left₀ hbd.le (by linarith) 2
  have h3 := one_div_le_one_div_of_le (sq_pos_of_pos hbd) h2
  have h4 := one_div_le_one_div_of_le (sq_pos_of_pos hbe) h1
  exact mul_le_mul (by linarith) (sub_le_sub_right h4 _) (sub_nonneg.mpr h3) (by linarith)

/-- A core beta enclosing the 5 T reference forces a finite, narrow range of layer
thicknesses. This necessary test is independent of the small-amplitude shape argument. -/
theorem reference_thickness_interval {d β : ℝ} (hd : 0 < d) (hb : d < 0.999)
    (hl : 0.03221 ≤ β) (hu : β ≤ 0.03222)
    (hβ : β = 10 * d * (1 / (0.999 - d) ^ 2 - 1 / 0.999 ^ 2)) :
    0.0388 < d ∧ d < 0.0389 := by
  constructor
  · by_contra! h
    have hh := normalized_beta_mono hd.le h (by norm_num : (0.0388 : ℝ) < 0.999)
    rw [← hβ] at hh
    norm_num at hh
    linarith
  · by_contra! h
    have hh := normalized_beta_mono (by norm_num : (0 : ℝ) ≤ 0.0389) h hb
    rw [← hβ] at hh
    norm_num at hh
    linarith

end PlasmaLean.Equilibrium.NeutralizedSheets
