/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic

/-!
# Decay on first-exit chords

The boundary-flux probability weights oriented chords by their projected area.
The Euclidean change of variables and its hypotheses are given in N-247.
Chord lengths in the first theorems are measured in decay lengths.
-/

public section
open MeasureTheory

namespace PlasmaLean.Design.NeutronEscapeArea

/-- An affine majorant of the integrated survival on a chord. -/
theorem chord_tangent (q m : ℝ) :
    1 - Real.exp (-q) ≤ 1 - Real.exp (-m) + Real.exp (-m) * (q - m) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (m - q)) (Real.exp_pos (-m)).le
  rw [← Real.exp_add, show -m + (m - q) = -q by ring] at h
  linarith

/-- Given boundary-flux probability, an actual integral inequality at the
mean chord length. Bounded Euclidean chords have the two required moments. -/
theorem integrated_chords {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] {q : X → ℝ} {m : ℝ}
    (hq : Integrable q ν) (hSurv : Integrable (fun x => 1 - Real.exp (-q x)) ν)
    (hm : ∫ x, q x ∂ν = m) :
    (∫ x, 1 - Real.exp (-q x) ∂ν) ≤ 1 - Real.exp (-m) := by
  have hd := hq.sub (integrable_const (μ := ν) m)
  have ht : Integrable (fun x => 1 - Real.exp (-m) + Real.exp (-m) * (q x - m)) ν :=
    (integrable_const _).add (hd.const_mul _)
  have h := integral_mono hSurv ht (fun x => chord_tangent (q x) m)
  refine h.trans_eq ?_
  rw [integral_add (f := fun _ : X => 1 - Real.exp (-m))
    (g := fun x => Real.exp (-m) * (q x - m)) (integrable_const _) (hd.const_mul _),
    integral_const_mul, integral_sub hq (integrable_const m), hm]
  simp

/-- If the average survival fraction must exceed a prescribed target, a
single point on the chord envelope can rule out every larger mean length. -/
theorem required_short_chord {x t target : ℝ}
    (h : target * x ≤ 1 - Real.exp (-x))
    (ht : 1 - Real.exp (-t) < target * t) (hs : Real.exp (-t) ≤ target) :
    x < t := by
  by_contra! hx
  have hp := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hx)
  nlinarith only [h, ht, chord_tangent x t, hp]

private theorem exp_negative_lower (x : ℝ) (n : ℕ) (hn : 0 < n)
    (hbase : 0 ≤ 1 - x / n) :
    (1 - x / n) ^ n ≤ Real.exp (-x) := by
  have hcast : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  calc
    _ ≤ Real.exp (-x / n) ^ n := pow_le_pow_left₀ hbase
      (by simpa [neg_div, sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-x / n)) n
    _ = _ := by rw [← Real.exp_natCast_mul, show (n : ℝ) * (-x / n) = -x by field_simp]

private theorem exp_negative_upper {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 / (1 + x) := by
  rw [Real.exp_neg, inv_eq_one_div]
  apply one_div_le_one_div_of_le (by linarith)
  linarith only [Real.add_one_le_exp x]

/-- Crediting 11.4 MeV per birth against the 15.6 MeV ceiling requires
mean chord length below two thirds of a decay length. -/
theorem credit_radius {x : ℝ} (h : (19 / 26) * x ≤ 1 - Real.exp (-x)) : x < 2 / 3 := by
  apply required_short_chord h
  · have he := exp_negative_lower (2 / 3) 256 (by norm_num) (by norm_num)
    exact sub_lt_iff_lt_add.mpr (by
      have : (1 - (19 / 26 : ℝ) * (2 / 3)) < (1 - (2 / 3 : ℝ) / 256) ^ 256 := by norm_num
      linarith)
  · exact (exp_negative_upper (by norm_num : 0 ≤ (2 / 3 : ℝ))).trans (by norm_num)

/-- For 95% of actual emitted energy the necessary radius is smaller. -/
theorem actual_energy_radius {x : ℝ} (h : (19 / 20) * x ≤ 1 - Real.exp (-x)) :
    x < 13 / 125 := by
  apply required_short_chord h
  · have he := exp_negative_lower (13 / 125) 256 (by norm_num) (by norm_num)
    change (1 - (13 / 125 : ℝ) / 256) ^ 256 ≤ _ at he
    have hh : (1 - (19 / 20 : ℝ) * (13 / 125)) < (1 - (13 / 125 : ℝ) / 256) ^ 256 := by
      norm_num
    linarith only [hh, he]
  · exact (exp_negative_upper (by norm_num : 0 ≤ (13 / 125 : ℝ))).trans (by norm_num)

/-- Active chords consume two end intervals of nondeep volume. Even their
maximum possible one-sided surviving integral cannot supply the desired credit. -/
theorem thick_deep_core {total deep projection returned : ℝ} (hD : 0 < deep)
    (hshare : (19 / 20) * total ≤ deep) (hends : 32 * projection ≤ total - deep)
    (hflight : returned ≤ 165 * projection) :
    returned / deep ≤ 165 / 608 := by
  apply (div_le_iff₀ hD).2
  linarith

/-- Including decay across the final 16 light-seconds gives a strict quarter
ceiling for deep births, even when absorption is perfect at the plateau edge. -/
theorem deep_quarter {total deep projection returned : ℝ} (hD : 0 < deep)
    (hP : 0 ≤ projection) (hshare : (19 / 20) * total ≤ deep)
    (hends : 32 * projection ≤ total - deep)
    (hflight : returned ≤ (165 * Real.exp (-(16 / 165))) * projection) :
    returned / deep < 1 / 4 := by
  have he := exp_negative_upper (by norm_num : 0 ≤ (16 / 165 : ℝ))
  have hrate : (165 * Real.exp (-(16 / 165))) ≤ (165 * (165 / 181) : ℝ) := by
    linarith
  have hret := hflight.trans (mul_le_mul_of_nonneg_right hrate hP)
  apply (div_lt_iff₀ hD).2
  linarith

/-- A 99% angular belt with a path bound of 15 enclosing radii can retain
over 95% of actual energy at ideal first impact, including free decay. -/
theorem near_collector {radius length : ℝ} (hl : 0 < length)
    (hr : radius ≤ length / 400) :
    19 / 20 < 99 / 100 * Real.exp (-(15 * radius / length)) := by
  have h : 15 * radius / length ≤ 15 / 400 := (div_le_iff₀ hl).2 (by linarith)
  linarith only [h, Real.add_one_le_exp (-(15 * radius / length))]

/-- At the 3% stopping time the remaining fuel on the deep plateau
alone bounds all nondeep births by the initially uncredited share. The
counts use one common normalization by the initial number of D-T pairs. -/
theorem edge_inventory {f edge deep remaining : ℝ} (hb : deep = 0.03 * f)
    (hr : 0.97 * f ≤ remaining) (hstock : deep + edge + remaining ≤ 1) :
    edge ≤ 1 - f := by linarith

/-- If 98.5% participate, even giving every possible outside event its
full neutron energy fails the 60 keV startup at efficiency product 0.20.
The 8.07-second lower time permits sizing the protective depth at the
actual first crossing. No positive exterior standoff is used. -/
theorem full_inventory_exclusion {f projection escaped edge total : ℝ}
    (hf : 0.985 ≤ f) (hends : (2 * 8.07) * projection ≤ 1 - f)
    (hflight : escaped ≤ 160 * projection)
    (hedge : edge ≤ 1 - f)
    (henergy : total ≤ 0.03 * 14.65 * escaped + 15.6 * edge) :
    1000 * 0.20 * total < 60 := by linarith

end PlasmaLean.Design.NeutronEscapeArea
