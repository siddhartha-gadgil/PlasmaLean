/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# A passive resistive-wall mode on a finite pulse

The thin-shell, incompressible cylindrical reduction supplies a modal mass, wall time and
two signed interface stiffnesses. A positive growth rate solves the scalar dispersion
relation below. The theorems give its existence, uniqueness, sign brackets and an
all-prefix displacement test for the growing eigenmode at its declared seed amplitude.
-/

public section
namespace PlasmaLean.Stability.ResistiveWall

open Set

/-- Positive mass and wall time; the exterior is unstable with a transparent wall
and stable with a perfectly conducting wall for the selected mode. -/
structure Mode where
  mass : ℝ
  wallTime : ℝ
  transparent : ℝ
  conducting : ℝ
  mass_pos : 0 < mass
  time_pos : 0 < wallTime
  transparent_neg : transparent < 0
  conducting_pos : 0 < conducting

/-- Cubic from the interface inertia and passive wall-flux equation. -/
@[expose] def Mode.dispersion (m : Mode) (g : ℝ) : ℝ :=
  m.mass * g ^ 2 * (1 + g * m.wallTime) + m.transparent + g * m.wallTime * m.conducting

theorem Mode.dispersion_strictMono (m : Mode) : StrictMonoOn m.dispersion (Ici 0) := by
  intro x hx y _ hxy
  have hx' : 0 ≤ x := hx
  have hy : 0 < y := hx'.trans_lt hxy
  have hf : 0 < m.mass * m.wallTime * (y ^ 2 + x*y + x ^ 2) +
      m.mass * (y + x) + m.wallTime * m.conducting := by
    have hm := m.mass_pos
    have ht := m.time_pos
    have hc := m.conducting_pos
    positivity
  have h := mul_pos (sub_pos.mpr hxy) hf
  unfold Mode.dispersion
  nlinarith only [h]

/-- The inertial growth rate lies between zero and the massless wall-mode rate.
The formula supplies an upper bracket even at very small finite conductance. -/
theorem Mode.exists_unique_growth (m : Mode) :
    ∃! g : ℝ, 0 < g ∧ m.dispersion g = 0 := by
  let upper := -m.transparent / (m.wallTime * m.conducting)
  have hd := mul_pos m.time_pos m.conducting_pos
  have hu : 0 < upper := div_pos (neg_pos.mpr m.transparent_neg) hd
  have hid : upper * m.wallTime * m.conducting = -m.transparent := by
    dsimp [upper]
    field_simp [m.time_pos.ne', m.conducting_pos.ne']
  have hhigh : 0 < m.dispersion upper := by
    unfold Mode.dispersion
    rw [hid]
    have hm := m.mass_pos
    have ht := m.time_pos
    linarith only [show 0 < m.mass * upper ^ 2 * (1 + upper * m.wallTime) by positivity]
  have hzero : m.dispersion 0 < 0 := by simpa [Mode.dispersion] using m.transparent_neg
  have hc : Continuous m.dispersion := by unfold Mode.dispersion; fun_prop
  obtain ⟨g, hg, hz⟩ := intermediate_value_Icc hu.le hc.continuousOn ⟨hzero.le, hhigh.le⟩
  refine ⟨g, ⟨lt_of_le_of_ne hg.1 ?_, hz⟩, ?_⟩
  · rintro rfl
    exact hzero.ne hz
  · rintro k ⟨hk, hkz⟩
    exact m.dispersion_strictMono.injOn hk.le hg.1 (hkz.trans hz.symm)

/-- A verified negative sign at any nonnegative test rate is a lower growth bracket. -/
theorem Mode.rate_gt_of_negative (m : Mode) {test g : ℝ} (ht : 0 ≤ test) (hg : 0 ≤ g)
    (hsign : m.dispersion test < 0) (hroot : m.dispersion g = 0) : test < g := by
  by_contra! h
  have hm := m.dispersion_strictMono.monotoneOn hg ht h
  linarith

/-- Bound on the amplitude of one growing eigenmode over a closed pulse interval. -/
@[expose] def WithinDisplacement (seed cap rate duration : ℝ) : Prop :=
  ∀ t ∈ Icc 0 duration, seed * Real.exp (rate * t) ≤ cap

/-- Every prefix of a growing eigenmode fits a specified displacement tolerance
exactly when the duration fits its logarithmic growth-time budget. -/
theorem all_prefixes_iff {seed cap rate duration : ℝ}
    (hseed : 0 < seed) (hcap : 0 < cap) (hrate : 0 < rate) (ht : 0 ≤ duration) :
    WithinDisplacement seed cap rate duration ↔
      duration ≤ Real.log (cap / seed) / rate := by
  have htime : seed * Real.exp (rate * duration) ≤ cap ↔
      duration ≤ Real.log (cap / seed) / rate := by
    calc
      _ ↔ Real.exp (rate * duration) ≤ cap / seed := by
        rw [le_div_iff₀ hseed, mul_comm seed]
      _ ↔ rate * duration ≤ Real.log (cap / seed) :=
        (Real.le_log_iff_exp_le (div_pos hcap hseed)).symm
      _ ↔ _ := by rw [le_div_iff₀ hrate, mul_comm duration rate]
  constructor
  · exact fun h => htime.mp (h duration ⟨ht, le_rfl⟩)
  · intro h t hbounds
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hbounds.2 hrate.le)) hseed.le).trans (htime.mpr h)

/-- A conservative straight-collar trial at 80 inverse seconds. The wall and inertial
terms are normalized to the same magnetic energy as the static trial. The comparison
to a trial on the perturbed torus and the spectral argument are analytical inputs. -/
theorem trial_pencil_eighty_negative {s wall inertia pencil : ℝ}
    (hs : 0.1288 ≤ s) (hs' : s ≤ 0.1290)
    (hw : wall ≤ 0.000158) (hm : inertia ≤ 0.00000000014)
    (htrial : pencil ≤ s * ((41 / 9) / (1 + (41 / 9) * (1 - 3 * s / 4)) - 1) +
      80 * wall + inertia) : pencil < -0.0013 := by
  let den := 1 + (41 / 9 : ℝ) * (1 - 3 * s / 4)
  have hden : 0 < den := by dsimp [den]; linarith
  have hstatic : s * ((41 / 9) / den - 1) < -0.014 := by
    rw [mul_sub, mul_one, ← mul_div_assoc, sub_lt_iff_lt_add, div_lt_iff₀ hden]
    dsimp [den]
    nlinarith [mul_nonneg (show 0 ≤ s by linarith) (sub_nonneg.mpr hs')]
  change pencil ≤ s * ((41 / 9) / den - 1) + 80 * wall + inertia at htrial
  linarith only [htrial, hstatic, hw, hm]

end PlasmaLean.Stability.ResistiveWall
