/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Stability.TiltedWallPulse
import Mathlib.Tactic

/-!
# Scaling a fixed current-carrying shaped-wall state and its passive liner

Dilation multiplies the toroidal current and the clearance by D. At fixed
field strengths the thin-liner energy penalty scales as 1/D, and the
bulk-conductor penalty scales as 1/D². The inequalities below test
whether the associated finite-time certificates fit a total current cap.
-/

public section
namespace PlasmaLean.Design.LinerDilation

/-- Rescaling the static gap and the cross-gap field coupling rescales the
square-completion surface penalty by one inverse length. -/
theorem sheet_penalty {D g a L : ℝ} (hD : 0 < D) (ha : a < g) :
    (L / D) ^ 2 / (g / D - a / D) = L ^ 2 / (g - a) / D := by
  rw [← sub_div]
  field_simp [hD.ne', (sub_pos.mpr ha).ne']

/-- At fixed geometry in normalized coordinates choose the largest allowed
dilation. This is exact feasibility of the stated *sufficient certificate*
for the conducting sheet, including clearance and the launch current cap. -/
theorem sheet_window {I cap d buffer Dmin C T σ logRatio : ℝ}
    (hI : 0 < I) (hcap : 0 < cap) (hd : 0 ≤ d) (hconduct : 0 ≤ σ * logRatio) :
    (∃ D : ℝ, 0 < D ∧ Dmin ≤ D ∧ D * I ≤ cap ∧ buffer < D * d ∧
      C * T ≤ D * (σ * logRatio)) ↔
    Dmin ≤ cap / I ∧ buffer < cap / I * d ∧ C * T ≤ cap / I * (σ * logRatio) := by
  constructor
  · rintro ⟨D, _, hmin, hbudget, hb, hs⟩
    have h := (le_div_iff₀ hI).2 hbudget
    exact ⟨hmin.trans h, hb.trans_le (mul_le_mul_of_nonneg_right h hd),
      hs.trans (mul_le_mul_of_nonneg_right h hconduct)⟩
  · rintro ⟨hmin, hb, hs⟩
    exact ⟨cap / I, div_pos hcap hI, hmin, (div_mul_cancel₀ cap hI.ne').le, hb, hs⟩

/-- The same current window for a finite-thickness conductor dilated in all
directions; its bulk penalty is proportional to the inverse squared scale. -/
theorem bulk_window {I cap d buffer Dmin C T σ logRatio : ℝ}
    (hI : 0 < I) (hcap : 0 < cap) (hd : 0 ≤ d) (hconduct : 0 ≤ σ * logRatio) :
    (∃ D : ℝ, 0 < D ∧ Dmin ≤ D ∧ D * I ≤ cap ∧ buffer < D * d ∧
      C * T ≤ D ^ 2 * (σ * logRatio)) ↔
    Dmin ≤ cap / I ∧ buffer < cap / I * d ∧
      C * T ≤ (cap / I) ^ 2 * (σ * logRatio) := by
  constructor
  · rintro ⟨D, hD, hmin, hbudget, hb, hs⟩
    have h := (le_div_iff₀ hI).2 hbudget
    exact ⟨hmin.trans h, hb.trans_le (mul_le_mul_of_nonneg_right h hd),
      hs.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD.le h 2) hconduct)⟩
  · rintro ⟨hmin, hb, hs⟩
    exact ⟨cap / I, div_pos hcap hI, hmin, (div_mul_cancel₀ cap hI.ne').le, hb, hs⟩

end PlasmaLean.Design.LinerDilation
