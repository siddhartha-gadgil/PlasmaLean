/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Charged heat exhaust or pressure headroom in a finite fusion cycle

Internal collisions may redistribute the energy of newborn alphas. A lower
bound on pressure per unit retained kinetic energy follows from the
relativistic momentum moment and the energy fraction at modest Lorentz
factor. All extensive quantities concern the same region and cycle.
-/

public section
namespace PlasmaLean.Design.CollisionalAshBudget

/-- If at least 90 percent of final charged kinetic energy is carried at
Lorentz factor at most 1.2, integrated isotropic pressure costs at least
7/12 of the kinetic energy. The hard tail can have unbounded particle energy. -/
theorem pressure_of_soft_energy {U soft hard PV : ℝ}
    (hs : 0.9 * U ≤ soft) (ht : soft + hard = U)
    (hm : (1 + (1 : ℝ) / 1.2) * soft + hard ≤ 3 * PV) : 7 * U ≤ 12 * PV := by
  linarith only [hs, ht, hm]

/-- A lower charged energy of 2.33 MeV per event and a full-startup net
cycle imply an extensive pressure or exhaust budget, even if internal
collisions completely transfer alpha energy to electrons and other ions.
Y is the event count times the joule-per-MeV conversion. -/
theorem retained_energy_or_exhaust {PV₀ PV E₀ E Y exported : ℝ} (hP : 0 < PV₀)
    (hstart : 1.5 * PV₀ ≤ E₀) (hcycle : E₀ < 0.2 * 17.589 * Y)
    (hretain : E₀ + 2.33 * Y ≤ E + exported) (hpressure : 7 * E ≤ 12 * PV) :
    2.49 * PV₀ < 12 / 7 * PV + exported := by
  linarith only [hstart, hcycle, hretain, hpressure, hP]

/-- No charged heat extraction forces at least 45 percent pressure-volume
headroom. Expansion contributes to the extensive budget. -/
theorem no_exhaust_headroom {PV₀ PV : ℝ} (hp : 0 < PV₀)
    (budget : 2.49 * PV₀ < 12 / 7 * PV + 0) : 1.45 * PV₀ < PV := by
  linarith only [hp, budget]

/-- Holding the charged pressure-volume stock at launch level requires
exhaust, work or another excluded energy store above 0.77 times that
initial pressure-volume stock by the end of the burn. -/
theorem exhaust_at_fixed_pressure_volume {PV₀ PV exported : ℝ} (hp : 0 < PV₀)
    (hcap : PV ≤ PV₀) (budget : 2.49 * PV₀ < 12 / 7 * PV + exported) :
    0.77 * PV₀ < exported := by
  linarith only [hp, hcap, budget]

/-- In a closed fixed-pressure-volume cycle, avoiding the exhaust bound
via very energetic particles would require over 75% of all charged kinetic
energy in the high-energy tail above Lorentz factor 1.2. -/
theorem required_hard_tail {PV₀ PV U soft hard : ℝ} (hp : 0 < PV₀) (hcap : PV ≤ PV₀)
    (hretain : 2.49 * PV₀ < U) (ht : soft + hard = U)
    (hm : (1 + (1 : ℝ) / 1.2) * soft + hard ≤ 3 * PV) : 0.75 * U < hard := by
  linarith only [hp, hcap, hretain, ht, hm]

/-- For a nominal 40 keV of pressure-volume per initial fuel pair, particle
exhaust alone cannot remove the required heat within a 5% number-loss
allowance unless the mean exhaust energy exceeds 154 keV per particle. -/
theorem selective_exhaust {A n meanEnergy : ℝ} (hn : 0 ≤ n) (hcap : n ≤ 0.2)
    (hloss : 0.77 * 40 < A) (hcarry : A ≤ n * meanEnergy) : 154 < meanEnergy := by
  by_contra! hlow
  linarith only [mul_le_mul_of_nonneg_left hlow hn, hcap, hloss, hcarry]

/-- An open homogeneous model can exactly preserve charged scalar pressure
by removing a suitable share of newborn alphas and two electrons per
removed alpha. The symbols denote mean pressure moments per particle
for the newly born alpha, the two consumed fuel ions and a removed electron. -/
theorem charge_balanced_share {alpha fuel electron : ℝ} (ha : 0 < alpha)
    (hf : 0 ≤ fuel) (he : 0 ≤ electron) (hrise : fuel < alpha) :
    ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧
      (1 - x) * alpha = fuel + 2 * x * electron ∧
      -(2 : ℝ) + 2 * (1 - x) + 2 * x = 0 := by
  have hden : 0 < alpha + 2 * electron := by linarith
  refine ⟨(alpha - fuel) / (alpha + 2 * electron),
    div_pos (sub_pos.mpr hrise) hden, (div_le_one hden).2 (by linarith), ?_, by ring⟩
  field_simp
  ring

/-- Lower selective-exhaust share for the narrow stopping-time fuel
spectra, with pressure moments in MeV. -/
theorem narrow_share {x alpha fuel electron : ℝ} (hx : 0 ≤ x) (hα : 1.636 ≤ alpha)
    (hf : fuel ≤ 0.0203) (he : electron ≤ 0.010)
    (keep : (1 - x) * alpha ≤ fuel + 2 * x * electron) : 0.975 < x := by
  by_contra! hlow
  have h₁ := mul_le_mul_of_nonneg_left hα (show 0 ≤ 1 - x by linarith)
  have h₂ := mul_le_mul_of_nonneg_left he (show 0 ≤ 2 * x by linarith)
  linarith only [keep, h₁, h₂, hf, hlow]

/-- The weakly shaped hot core contains the round tube of radius 0.999a.
A liner within a fraction d of a from its boundary is inside the round
tube of radius (1.001+d)a. Both tubes share the same major circle. -/
theorem close_liner_volume {X V₀ Vf d : ℝ} (hX : 0 < X) (hd : 0 ≤ d) (hcap : d ≤ 0.2)
    (hinner : X * 0.999 ^ 2 ≤ V₀) (houter : Vf ≤ X * (1.001 + d) ^ 2) :
    Vf < 1.45 * V₀ := by
  have hsq := pow_le_pow_left₀ (show 0 ≤ 1.001 + d by linarith)
    (show 1.001 + d ≤ 1.201 by linarith) 2
  linarith only [houter, mul_le_mul_of_nonneg_left hsq hX.le, hX, hinner]

/-- In a one-percent liner gap a cap on mean pressure at its initial value
still forces export of more than 0.73 times the original pressure integral,
even if the plasma expands to fill the entire available volume. -/
theorem thin_liner_exhaust {P₀ P d A : ℝ} (hP : 0 < P₀) (hd : 0 ≤ d) (hgap : d ≤ 0.01)
    (hgeometry : 0.999 ^ 2 * P ≤ (1.001 + d) ^ 2 * P₀)
    (henergy : 2.49 * P₀ < 12 / 7 * P + A) : 0.73 * P₀ < A := by
  have hsq := pow_le_pow_left₀ (show 0 ≤ 1.001 + d by linarith)
    (show 1.001 + d ≤ 1.011 by linarith) 2
  linarith only [hgeometry, mul_le_mul_of_nonneg_right hsq hP.le, hP, henergy]

end PlasmaLean.Design.CollisionalAshBudget
