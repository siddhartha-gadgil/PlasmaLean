/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Contract.FinitePulse
import Mathlib.Tactic

/-! # Finite-pulse transport from a combined flux measurement

A kinetic calculation may give the entire signed particle or energy flux through a
surface. Local gains, fusion consumption, losses, work and any flux components excluded
from that measurement must be included in the corresponding net supply. The equalities
below reconcile those totals with the channels of the same operating history.
-/

public section
namespace PlasmaLean.Contract.CombinedPulseFlux
open Set

/-- A single control volume through one time, in joules or particles. Net supply
and outward transport are cumulative and signed. -/
def Fits (initial stored floor supply outward : ℝ) : Prop :=
  stored = initial + supply - outward ∧ outward ≤ initial + supply - floor

/-- Changing how the outward flux is partitioned leaves the physical test invariant
when the same net change is accounted for. -/
theorem fits_iff_split {initial stored floor supply outward remaining neo : ℝ}
    (account : supply - outward = remaining - neo) :
    Fits initial stored floor supply outward ↔
      stored = initial + remaining - neo ∧ neo ≤ initial - floor + remaining := by
  constructor <;> rintro ⟨hb, hf⟩ <;> constructor <;> linarith only [account, hb, hf]

/-- An upper bound on cumulative measured outward transport suffices if each prefix
has enough reserve to pay for it. Negative fluxes correspond to inward transport. -/
theorem fits_of_bound {initial stored floor supply outward bound : ℝ}
    (balance : stored = initial + supply - outward)
    (measured : outward ≤ bound) (reserve : bound ≤ initial + supply - floor) :
    Fits initial stored floor supply outward := ⟨balance, measured.trans reserve⟩

/-- Test actual combined heat and particle fluxes against the finite-time contract.
Reconciliation with the operating history must hold for every radius and prefix.
The energy supply includes unmeasured signed work, radiation, other species and
energy transfer from the fast reservoir according to the declared thermal convention. -/
theorem finite_transport_iff {s : PulseSpec} {h : PulseHistory s.duration}
    (heatSupply heatOut : ℝ → ℝ → ℝ) (particleSupply particleOut : PulseSpecies → ℝ → ℝ → ℝ)
    (heatAccount : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 s.duration,
      heatSupply r t - heatOut r t = (h.volume r).remainingHeat t - (h.volume r).neoEnergy t)
    (numberAccount : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 s.duration, ∀ i,
      particleSupply i r t - particleOut i r t =
        (h.volume r).remainingParticles i t - ((h.volume r).species i).neoParticles.total t) :
    FinitePulseTransport s h ↔
      (∀ r ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 s.duration,
        Fits ((h.volume r).energy 0) ((h.volume r).energy t) (s.energyFloor r t)
          (heatSupply r t) (heatOut r t)) ∧
      (∀ r ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 s.duration, ∀ i,
        Fits (((h.volume r).species i).inventory 0) (((h.volume r).species i).inventory t)
          (s.inventoryFloor i r t) (particleSupply i r t) (particleOut i r t)) := by
  constructor
  · intro ok
    refine ⟨fun r hr t ht => (fits_iff_split (heatAccount r hr t ht)).mpr ?_,
      fun r hr t ht i => (fits_iff_split (numberAccount r hr t ht i)).mpr ?_⟩
    · exact ⟨ok.energyBalance r hr t ht, ok.heatBudget r hr t ht⟩
    · exact ⟨ok.particlesBalance r hr t ht i, ok.particleBudget r hr t ht i⟩
  · rintro ⟨heat, fuel⟩
    have he r hr t ht := (fits_iff_split (heatAccount r hr t ht)).mp (heat r hr t ht)
    have hn r hr t ht i := (fits_iff_split (numberAccount r hr t ht i)).mp (fuel r hr t ht i)
    exact ⟨fun r hr t ht => (he r hr t ht).1, fun r hr t ht i => (hn r hr t ht i).1,
      fun r hr t ht => (he r hr t ht).2, fun r hr t ht i => (hn r hr t ht i).2⟩

/-- A positive net loss at every positive time fits a finite operating reserve even
when a larger outward contribution is partly offset by an inward component. -/
theorem inward_return_example {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Fits 100 (100 - 0.5 * t ^ 2) 99 0 (0.5 * t ^ 2) ∧
      0 - 0.5 * t ^ 2 = 3.5 * t ^ 2 - 4 * t ^ 2 := by
  refine ⟨⟨by ring, ?_⟩, by ring⟩
  nlinarith only [mul_self_le_mul_self ht.1 ht.2]

end PlasmaLean.Contract.CombinedPulseFlux
