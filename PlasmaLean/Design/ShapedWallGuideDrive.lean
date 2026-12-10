/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.ShapedWallStartup
import Mathlib.Tactic

/-!
# Pressure and current at variable guide drive

A normalized stable pressure sheet with current bounded linearly in its
pressure can carry prescribed dimensional pressure at arbitrarily small
positive enclosed current allowance by scaling the guide. The pulse ledger
can independently charge an unrecovered fraction of the magnetic energy.
-/

public section
namespace PlasmaLean.Design.ShapedWallGuideDrive

/-- Choose a common drive above any prescribed threshold. The normalized
pressure is in the known range and the amplified current bound fits the cap.
Length dilation D is fixed before choosing the drive. -/
theorem large_drive {pressure limit slope D cap low : ℝ} (hp : 0 < pressure)
    (hl : 0 < limit) (hc : 0 < cap) :
    ∃ b : ℝ, 0 < b ∧ low < b ∧ 0 < pressure / b ^ 2 ∧ pressure / b ^ 2 < limit ∧
      D * b * (slope * (pressure / b ^ 2)) < cap := by
  obtain ⟨b, hbmax⟩ := exists_gt (max (max 1 low)
    (max (pressure / limit) (D * slope * pressure / cap)))
  have hleft := (le_max_left _ _).trans_lt hbmax
  have hright := (le_max_right _ _).trans_lt hbmax
  have h1 := (le_max_left 1 low).trans_lt hleft
  have hb : 0 < b := by linarith
  have hpress := (div_lt_iff₀ hl).mp ((le_max_left _ _).trans_lt hright)
  have hcurrent := (div_lt_iff₀ hc).mp ((le_max_right _ _).trans_lt hright)
  refine ⟨b, hb, (le_max_right 1 low).trans_lt hleft, by positivity, ?_, ?_⟩
  · apply (div_lt_iff₀ (sq_pos_of_pos hb)).mpr
    nlinarith only [hpress, mul_nonneg hl.le (mul_nonneg hb.le (sub_nonneg.mpr h1.le))]
  · calc
      D * b * (slope * (pressure / b ^ 2)) = D * slope * pressure / b := by
        field_simp
      _ < _ := (div_lt_iff₀ hb).mpr (by linarith only [hcurrent])

/-- Apply dimensional homogeneity to the *same* admitted normalized state.
State is an arbitrary type witnessing the equilibrium and the ideal gap. -/
theorem same_state_at_pressure {S : Type*} (stable : S → ℝ → Prop) (current : S → ℝ)
    {pressure limit slope D cap low : ℝ} (hp : 0 < pressure) (hl : 0 < limit)
    (hD : 0 < D) (hc : 0 < cap)
    (family : ∀ q : ℝ, 0 < q → q < limit → ∃ s, stable s q ∧ |current s| ≤ slope * q) :
    ∃ (s : S) (b q : ℝ), 0 < b ∧ low < b ∧ stable s q ∧ b ^ 2 * q = pressure ∧
      |D * b * current s| < cap := by
  obtain ⟨b, hb, hlow, hq, hmax, hcap⟩ :=
    large_drive (slope := slope) (D := D) (low := low) hp hl hc
  obtain ⟨s, hs, hi⟩ := family _ hq hmax
  refine ⟨s, b, _, hb, hlow, hs, by field_simp, ?_⟩
  rw [abs_mul, abs_of_pos (mul_pos hD hb)]
  exact (mul_le_mul_of_nonneg_left hi (mul_pos hD hb).le).trans_lt hcap

/-- Plasma response grows quadratically in guide drive while the surface
potential couples linearly. The finite-conductivity penalty for a *fixed*
normalized sheet and geometry is invariant under a pure field rescaling. -/
theorem penalty_amplitude {b L g a : ℝ} (hb : 0 < b) (ha : a < g) :
    (b * L) ^ 2 / (b ^ 2 * g - b ^ 2 * a) = L ^ 2 / (g - a) := by
  rw [← mul_sub]
  field_simp [hb.ne', (sub_pos.mpr ha).ne']

/-- Eliminate the dimensional guide from a positive-export test when part
of its stored energy is charged in the electrical ledger. Quantities are
per unit heated volume, and a is the RMS guide/reference ratio lower bound. -/
theorem field_cost_duration {p ℓ I B η K t a χ μ heat : ℝ} (hp : 0 < p)
    (hℓ : 0 ≤ ℓ) (hI : 0 < I) (hχ : 0 ≤ χ) (hμ : 0 < μ)
    (cone : p * ℓ ≤ I * B)
    (net : heat + χ * (a * B) ^ 2 / (2 * μ) < η * K * t * p ^ 2) :
    2 * μ * I ^ 2 * heat + χ * (a * ℓ) ^ 2 * p ^ 2 <
      2 * μ * I ^ 2 * (η * K * t * p ^ 2) := by
  have hs := pow_le_pow_left₀ (mul_nonneg hp.le hℓ) cone 2
  have hw := mul_le_mul_of_nonneg_left hs (mul_nonneg hχ (sq_nonneg a))
  have he := (div_lt_iff₀ (show 0 < 2 * μ by positivity)).mp
    (show χ * (a * B) ^ 2 / (2 * μ) < η * K * t * p ^ 2 - heat by linarith only [net])
  nlinarith only [hw, mul_lt_mul_of_pos_left he (sq_pos_of_pos hI)]

/-- A 10 kA cap at four metres gives a field-energy duration floor in the
common-temperature thermal ledger for arbitrary guide strength. A coefficient
of 0.98 bounds the volume-mean squared field in reference units. -/
theorem ten_kiloamp_duration {p t : ℝ} (hp : 0 < p)
    (lower : 0.01 * 0.98 * 4 ^ 2 * p ^ 2 <
      2 * 1.25664e-6 * 10000 ^ 2 * (0.4 * 1.00176e-5 * t * p ^ 2)) :
    155.69 < t := by
  have hh : 0.01 * 0.98 * 4 ^ 2 <
      2 * 1.25664e-6 * 10000 ^ 2 * (0.4 * 1.00176e-5 * t) := by
    apply (mul_lt_mul_iff_left₀ (sq_pos_of_pos hp)).mp
    linarith only [lower]
  linarith only [hh]

end PlasmaLean.Design.ShapedWallGuideDrive
