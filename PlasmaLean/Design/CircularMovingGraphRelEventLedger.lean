/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelEvent

/-! # Conservative event calibration of a physical pulse history -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

variable {T : ℝ} {h : PulseHistory T}

/-- Exact observed event rates on the same cuts as the literal physical history.
The model must identify each rate with its actual local reactions. -/
structure EventLedger (h : PulseHistory T) where
  events : ℝ → PulseRate T
  localRate : ∀ r ∈ Ioc (0:ℝ) 1, ∀ t ∈ Icc 0 T,
    (events r).rate t ∈ Icc 0 ((events 1).rate t)
  literal : ∀ r ∈ Ioc (0:ℝ) 1, ∀ t ∈ Icc 0 T,
    (h.volume r).fusion.rate t = Q*Fusion.keV*(events r).rate t

namespace EventLedger
variable (l : EventLedger h)

/-- Report the fixed-energy event measurement in the contract field. All physical
balances continue to use the original history and include the surplus. -/
def calibrated : PulseHistory T :=
  { h with volume := fun r => { h.volume r with fusion := normalized (l.events r) } }

/-- The calibrated history inherits the local source comparisons. -/
theorem local_fusion {r t} (hr : r ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc 0 T) :
    (l.calibrated.volume r).fusion.rate t ∈ Icc 0 (l.calibrated.fusion.rate t) := by
  obtain ⟨p,q⟩ := l.localRate r hr t ht
  exact ⟨mul_nonneg event_unit_pos.le p,mul_le_mul_of_nonneg_left q event_unit_pos.le⟩

/-- Cumulative event counts are nonnegative, even on the zero prefix. -/
theorem count_nonneg {r t} (hr : r ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc 0 T) :
    0 ≤ (l.events r).total t := by
  simpa only [PulseRate.total_const,mul_zero] using
    (PulseRate.const T 0).total_mono (l.events r) (fun u hu => (l.localRate r hr u hu).1) ht

/-- The observed release and the physical rate have equal prefix integrals.
No assumptions outside the specified flat top are needed. -/
theorem literal_total {r t} (hr : r ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc 0 T) :
    (h.volume r).fusion.total t = (physical (l.events r)).total t :=
  le_antisymm ((h.volume r).fusion.total_mono _ (fun s hs => (l.literal r hr s hs).le) ht)
    ((physical (l.events r)).total_mono _ (fun s hs => (l.literal r hr s hs).ge) ht)

/-- Exact split of the physical power at every measured cut. -/
theorem power_split {r t} (hr : r ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc 0 T) :
    (h.volume r).fusion.rate t =
      (l.calibrated.volume r).fusion.rate t + (surplus (l.events r)).rate t :=
  (l.literal r hr t ht).trans (split_rate (l.events r) t)

/-- Exact split on every prefix. The surplus stays in the physical ledger. -/
theorem energy_split {r t} (hr : r ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc 0 T) :
    (h.volume r).fusion.total t =
      (l.calibrated.volume r).fusion.total t + (surplus (l.events r)).total t :=
  (l.literal_total hr ht).trans (split_total (l.events r) t)

/-- The fixed event measurement never exceeds literal release. -/
theorem conservative {r t} (hr : r ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc 0 T) :
    (l.calibrated.volume r).fusion.total t ≤ (h.volume r).fusion.total t := by
  rw [l.literal_total hr ht,physical,eventPower_total]
  change (normalized (l.events r)).total t ≤ _
  rw [normalized,eventPower_total]
  exact mul_le_mul_of_nonneg_right release_gap.le (l.count_nonneg hr ht)

/-- The contract recovers the exact fuel count on every measured prefix. -/
theorem exact_count (r t : ℝ) (i : PulseSpecies) :
    i.burned ((l.calibrated.volume r).fusion.total t) = consumed i ((l.events r).total t) :=
  normalized_count (l.events r) t i

/-- Signed physical count equations, recording one D and T per event. -/
def CountBalance : Prop :=
  ∀ r ∈ Ioc (0:ℝ) 1, ∀ t ∈ Icc 0 T, ∀ i : PulseSpecies,
    let p := (h.volume r).species i
    p.inventory t = p.inventory 0 + (p.fueling.total t + p.otherSource.total t -
      consumed i ((l.events r).total t) - p.otherParticles.total t) - p.neoParticles.total t

/-- Exact physical count balances become the contract prefix balances under calibration. -/
theorem particles (b : l.CountBalance) (r : ℝ) (hr : r ∈ Ioc (0:ℝ) 1)
    (t : ℝ) (ht : t ∈ Icc 0 T) (i : PulseSpecies) :
    let p := (l.calibrated.volume r).species i
    p.inventory t = p.inventory 0 + (l.calibrated.volume r).remainingParticles i t -
      p.neoParticles.total t := by
  simp only [PulseVolume.remainingParticles,l.exact_count]
  exact b r hr t ht i

/-- Literal power in the fixed field is incompatible with the transport contract
on any cut and prefix with a strictly positive event count. -/
theorem reject_literal {s : PulseSpec} {raw : PulseHistory s.duration}
    (ledger : EventLedger raw) (b : ledger.CountBalance)
    {r t} (hr : r ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc 0 s.duration)
    (positive : 0 < (ledger.events r).total t) : ¬FinitePulseTransport s raw := by
  intro c
  have x := c.particlesBalance r hr t ht .deuterium
  have y := b r hr t ht .deuterium
  simp only [PulseVolume.remainingParticles,ledger.literal_total hr ht] at x
  simp only [consumed] at y
  linarith only [x,y,(physical_overcount positive).1]

end EventLedger

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
