/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelEventLedger

/-! # Alpha credits and absorbed gain in the physical and event ledgers -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

namespace EventLedger

variable {s : PulseSpec} {h : PulseHistory s.duration} (l : EventLedger h)

/-- Physical measurements used for the transport and operating limits.
Event counts, the prefix alpha cap and the gain test are supplied separately. -/
structure Measurements (s : PulseSpec) (h : PulseHistory s.duration) : Prop where
  energy : ∀ r ∈ Ioc (0:ℝ) 1, ∀ t ∈ Icc 0 s.duration,
    (h.volume r).energy t = (h.volume r).energy 0 + (h.volume r).remainingHeat t -
      (h.volume r).neoEnergy t
  thermal : ∀ r ∈ Ioc (0:ℝ) 1, ∀ t ∈ Icc 0 s.duration,
    (s.energyFloor r t : ℝ) ≤ (h.volume r).energy t
  counts : ∀ r ∈ Ioc (0:ℝ) 1, ∀ t ∈ Icc 0 s.duration, ∀ i,
    (s.inventoryFloor i r t : ℝ) ≤ ((h.volume r).species i).inventory t
  core : ∀ r ∈ Icc (0:ℝ) s.coreRadius.val, ∀ t ∈ Icc 0 s.duration, ∀ i,
    (s.densityFloor i r t).val ≤ ((h.volume r).species i).density t ∧
    (s.temperatureFloor i r t).val ≤ ((h.volume r).species i).temperature t
  edge : ∀ t ∈ Icc 0 s.duration, ∀ i, ((h.volume 1).species i).temperature t ≤ s.edgeLimit i
  aux : ∀ t ∈ Icc 0 s.duration, (h.volume 1).aux.rate t ∈ Icc (0:ℝ) (s.auxLimit t)
  fueling : ∀ t ∈ Icc 0 s.duration, ∀ i,
    ((h.volume 1).species i).fueling.rate t ∈ Icc (0:ℝ) (s.fuelingLimit i t)
  wall : ∀ t ∈ Icc 0 s.duration, h.wallTemperature t ∈ Icc (0:ℝ) s.wallTempLimit ∧
    h.wallHeatFlux t ∈ Icc (0:ℝ) s.wallFluxLimit
  localInputs : ∀ r ∈ Ioc (0:ℝ) 1, ∀ t ∈ Icc 0 s.duration,
    (h.volume r).aux.rate t ∈ Icc (0:ℝ) ((h.volume 1).aux.rate t) ∧
    (h.volume r).alphaDep.rate t ∈ Icc (0:ℝ) ((h.volume 1).alphaDep.rate t) ∧
    0 ≤ (h.volume r).radiation.rate t ∧ ∀ i, ((h.volume r).species i).fueling.rate t ∈
      Icc (0:ℝ) (((h.volume 1).species i).fueling.rate t)

/-- The physical credit at the actual mass ratio is the calibrated credit exactly. -/
theorem alpha_credit {t} (ht : t ∈ Icc 0 s.duration) :
    3500/Q*h.fusion.total t =
      Fusion.alphaEnergy/Fusion.fusionEnergy*l.calibrated.fusion.total t := by
  change 3500/Q*(h.volume 1).fusion.total t = _
  rw [l.literal_total (right_mem_Ioc.mpr one_pos) ht,physical_alpha]
  exact (normalized_alpha (l.events 1) t).symm

/-- The allowed initial reservoir plus the 3500 keV cumulative credit per event. -/
def AlphaCap : Prop :=
  ∀ t ∈ Icc 0 s.duration, (h.volume 1).alphaDep.total t ≤
    s.initialFastEnergy + 3500*Fusion.keV*(l.events 1).total t

/-- Equivalent all-prefix formulation using only literal physical release. -/
theorem alpha_iff : l.AlphaCap ↔
    ∀ t ∈ Icc 0 s.duration, (h.volume 1).alphaDep.total t ≤
      s.initialFastEnergy + 3500/Q*h.fusion.total t := by
  unfold AlphaCap
  apply forall_congr'
  intro t
  apply forall_congr'
  intro ht
  rw [l.alpha_credit ht]
  change _ ↔ _ ≤ _ + Fusion.alphaEnergy/Fusion.fusionEnergy*(normalized (l.events 1)).total t
  rw [normalized_alpha]

/-- The contract uses the correct event counts and hence the signed prefix identities. -/
theorem transport (b : l.CountBalance) (m : Measurements s h) :
    FinitePulseTransport s l.calibrated :=
  .of_profile_floors m.energy (l.particles b) m.thermal m.counts

/-- All operating limits transfer with the event-calibrated prefix credit. -/
theorem limits (m : Measurements s h) (c : l.AlphaCap) :
    PulseOperatingLimits s l.calibrated := by
  refine ⟨m.core,m.edge,m.aux,m.fueling,m.wall,?_,?_⟩
  · intro r hr t ht
    obtain ⟨p,q,w,u⟩ := m.localInputs r hr t ht
    exact ⟨p,q,w,l.local_fusion hr ht,u⟩
  · intro t ht
    rw [← l.alpha_credit ht]
    exact l.alpha_iff.mp c t ht

/-- Absorbed gain follows from a lower bound on the number of actual events, using the
conservative 17589 keV credit and the measured startup and auxiliary charges. -/
theorem performance {G : ℝ} {p : 0 < G} (goal : s.goal = .absorbedGain G p)
    (b : l.CountBalance) (m : Measurements s h) (c : l.AlphaCap)
    (pos : 0 < (h.startupAbsorbed : ℝ) + (h.volume 1).aux.total s.duration)
    (burn : G*((h.startupAbsorbed : ℝ) + (h.volume 1).aux.total s.duration) ≤
      17589*Fusion.keV*(l.events 1).total s.duration) :
    FinitePulsePerformance s l.calibrated := by
  have a := (PulseRate.const s.duration 0).total_mono (h.volume 1).aux
    (fun t ht => (m.aux t ht).1) (right_mem_Icc.mpr s.duration_pos.le)
  rw [PulseRate.total_const,mul_zero] at a
  rw [FinitePulsePerformance,goal]
  refine ⟨⟨l.transport b m,l.limits m c⟩,h.startupAbsorbed.val_nonneg,a,pos,?_⟩
  change _ ≤ (normalized (l.events 1)).total s.duration
  rw [normalized,eventPower_total]
  exact burn

/-- A positive absorbed-gain target met on the calibrated history is strictly exceeded
by the literal physical gain. This statement compares energies only. -/
theorem physical_gain {G : ℝ} {p : 0 < G} (goal : s.goal = .absorbedGain G p)
    (ok : FinitePulsePerformance s l.calibrated) :
    G < h.fusion.total s.duration /
      ((h.startupAbsorbed : ℝ) + (h.volume 1).aux.total s.duration) := by
  rw [FinitePulsePerformance,goal] at ok
  obtain ⟨_,_,_,pos,gain⟩ := ok
  refine (lt_div_iff₀ pos).mpr (lt_of_le_of_lt gain ?_)
  have n : 0 < (l.events 1).total s.duration := by
    have u := (mul_pos p pos).trans_le gain
    change 0 < (normalized (l.events 1)).total s.duration at u
    rw [normalized,eventPower_total] at u
    exact pos_of_mul_pos_right u event_unit_pos.le
  change (l.calibrated.volume 1).fusion.total s.duration < (h.volume 1).fusion.total s.duration
  rw [l.energy_split (right_mem_Ioc.mpr one_pos) (right_mem_Icc.mpr s.duration_pos.le)]
  exact lt_add_of_pos_right _ (surplus_pos n)

end EventLedger

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
