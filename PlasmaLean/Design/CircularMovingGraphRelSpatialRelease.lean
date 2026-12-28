/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialEvents

/-! # Fuel, physical release and deposition for the same accepted events -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract


namespace PulseEvents

variable {g : Geometry} {ρ : ℝ} {h : PulseHistory 10} {r t : ℝ}

/-- The fixed calibrated release plus the mass-defect surplus is the
physical release, using exactly the cut's measured event count. -/
theorem literal_split (h : PulseHistory 10) (r t : ℝ) :
    ((literal h).volume r).fusion.total t =
      (h.volume r).fusion.total t + (surplus (count h r)).total t := by
  simpa only [literal,normalized_eq] using split_total (count h r) t

theorem fuel (l : Retain.SpatialLedger g ρ h) (ht : t ∈ Retain.I) (i : PulseSpecies) :
    ((h.volume 1).species i).inventory t =
      launchShare i * g.count ρ - consumed i ((count h 1).total t) := by
  rw [l.counts ht,PulseHistory.fusion,← normalized_eq h 1,normalized_count]

theorem alpha (m : MeasuredMargins ρ h) (ht : t ∈ Retain.I) :
    0.00004*Fusion.keV*ρ*t ≤
      3500*Fusion.keV*(count h 1).total t - (h.volume 1).alphaDep.total t := by
  have a := m.reserve t ht
  rw [PulseHistory.fusion,← normalized_eq h 1,normalized_alpha] at a
  exact a

theorem count_pos (m : MeasuredMargins ρ h) : 0 < (count h 1).total 10 := by
  have j : 0 < Fusion.keV := by norm_num [Fusion.keV]
  have p := (mul_pos (mul_pos (by norm_num) j) m.positive).trans_le m.release
  rw [PulseHistory.fusion,total] at p
  exact pos_of_mul_pos_right p event_unit_pos.le

theorem gain (m : MeasuredMargins ρ h) :
    16.3396 < (literal h).fusion.total 10 /
      ((h.startupAbsorbed : ℝ)+(h.volume 1).aux.total 10) := by
  refine m.calibrated.trans_lt ((div_lt_div_iff_of_pos_right m.denominator).mpr ?_)
  rw [PulseHistory.fusion,PulseHistory.fusion,literal_split]
  exact lt_add_of_pos_right _ (surplus_pos (count_pos m))

end PulseEvents

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
