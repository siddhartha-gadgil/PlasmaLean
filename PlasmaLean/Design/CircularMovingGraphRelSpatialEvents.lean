/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialMargins
public import PlasmaLean.Design.CircularMovingGraphRelEventGain

/-! # Exact event measurements on each cut and prefix -/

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

def count (h : PulseHistory 10) (r : ℝ) :=
  eventPower Fusion.fusionEnergy⁻¹ (h.volume r).fusion

def literal (h : PulseHistory 10) : PulseHistory 10 :=
  { h with volume := fun r => { h.volume r with fusion := physical (count h r) } }

def ledger (l : Retain.SpatialLedger g ρ h) : EventLedger (literal h) where
  events := count h
  localRate _ hr _ ht :=
    let a := l.fusion.bound hr ht
    ⟨mul_nonneg (inv_nonneg.mpr event_unit_pos.le) a.1,
      mul_le_mul_of_nonneg_left a.2 (inv_nonneg.mpr event_unit_pos.le)⟩
  literal _ _ _ _ := rfl

theorem normalized_eq (h : PulseHistory 10) (r : ℝ) :
    Rel.normalized (count h r) = (h.volume r).fusion := by
  simp only [Rel.normalized,count,eventPower,mul_inv_cancel_left₀ event_unit_pos.ne']

theorem calibrated (l : Retain.SpatialLedger g ρ h) : (ledger l).calibrated = h := by
  simp only [EventLedger.calibrated,ledger,literal,normalized_eq]

theorem total (h : PulseHistory 10) (r t : ℝ) :
    (h.volume r).fusion.total t = Fusion.fusionEnergy * (count h r).total t :=
  (congrArg (fun k : PulseRate 10 => k.total t) (normalized_eq h r).symm).trans
    (eventPower_total _ _ _)

theorem balance (l : Retain.SpatialLedger g ρ h) : (ledger l).CountBalance := by
  intro r hr t ht i
  have a := l.particles r hr t ht i
  simp only [PulseVolume.remainingParticles] at a
  rw [← normalized_eq h r,normalized_count] at a
  exact a

theorem measured {W A O B E : Set Space} {U : ℝ → Set Space} {n : Nested A O E B U}
    {k : Finset (Fin 3 → ℤ)} {L : ℝ} {d : ℝ → ℝ → ℝ}
    {u : ℝ → Space → Cell} {P : Parameters} {s : SI.System W}
    (a : Rel.Kernel.Preparation)
    (l : Passed n (Operation.input s a.p P u).state.signals s.meter k L d h)
    (hr : r ∈ Ioc (0:ℝ) 1) (ht : t ∈ Retain.I) :
    (count h r).rate t = ∫ x in U r, (10:ℝ)^20 * Operation.events a.p P (Operation.restore u t x) := by
  change Fusion.fusionEnergy⁻¹ * (h.volume r).fusion.rate t = _
  rw [l.recorded.fusion r hr t ht,Cuts.mass,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  change _ * (10^20 * Fusion.fusionEnergy * _) = _
  rw [mul_comm (10^20:ℝ),mul_assoc,inv_mul_cancel_left₀ event_unit_pos.ne']

end PulseEvents

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
