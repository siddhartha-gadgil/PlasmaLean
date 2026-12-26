/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Charged pressure and energy gain when newborn alpha particles remain

For an isotropic fuel distribution each consumed momentum removes p·v/3
from the scalar pressure moment. A retained alpha contributes its own
momentum moment. Per-event quantities below are in MeV with c = 1.
-/

public section
namespace PlasmaLean.Design.RetainedAshPressure

/-- Lower lab momentum from the adverse CM boost and an upper alpha energy.
Mass/energy and momentum numbers use MeV and natural units. -/
theorem lab_alpha_moment {k β eStar mom energy moment : ℝ}
    (hk : 162 ≤ k) (hβ : 0 ≤ β) (hβ' : β ≤ 0.00713) (hs : eStar ≤ 3732)
    (hm : k - β * eStar ≤ mom) (he : 0 < energy) (he' : energy ≤ 3734)
    (moment_law : moment = mom ^ 2 / energy) : 4.909 < moment := by
  have hboost : β * eStar ≤ 0.00713 * 3732 :=
    (mul_le_mul_of_nonneg_left hs hβ).trans (by gcongr)
  have hmin : 135.39084 ≤ mom := by linarith only [hk, hm, hboost]
  have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 135.39084) hmin 2
  rw [moment_law, lt_div_iff₀ he]
  linarith only [he', hsq]

/-- Fuel with lab energy at most 60 keV per particle removes at most
0.24 MeV from the sum of the p·v moments in one D–T event. -/
theorem event_increment {alpha d tr : ℝ}
    (ha : 4.909 ≤ alpha) (hd : d ≤ 0.12) (ht : tr ≤ 0.12) :
    1.55 < (alpha - d - tr) / 3 := by linarith

/-- At 3% burn and 5e19 particles per cubic metre of each species,
the charged pressure rise exceeds 372 kPa in the isolated core. -/
theorem three_percent_load {events rise : ℝ} (hy : 0.03 * 5e19 ≤ events)
    (hm : (1.55 * 1.602176634e-13) * events ≤ rise) : 372000 < rise := by
  linarith only [hy, hm]

/-- Eliminate reaction count between full-startup net electricity and the
pressure increase. This uses the same event population for both quantities.
Each credited event supplies at most 17.590 MeV of nuclear energy. -/
theorem required_headroom {initial rise count mev : ℝ} (hp : 0 < initial)
    (hf : 1.55 * mev * count ≤ rise)
    (gain : 3 / 2 * initial < 0.2 * 17.590 * mev * count) :
    0.66 * initial < rise := by
  linarith only [hf, gain, hp]

/-- A known fraction of all credited reactions comes from a core of at
most the charged startup volume. The products of that subset are retained.
The result is stated already per unit full volume. -/
theorem core_fraction_headroom {initial rise total localCount mev : ℝ}
    (hp : 0 < initial) (hunit : 0 < mev) (hf : 1.55 * mev * localCount ≤ rise)
    (share : 0.95 * total ≤ localCount)
    (gain : 3 / 2 * initial < 0.2 * 17.590 * mev * total) :
    0.627 * initial < rise := by
  linarith only [hf, gain, mul_le_mul_of_nonneg_left share hunit.le, hp]

end PlasmaLean.Design.RetainedAshPressure
