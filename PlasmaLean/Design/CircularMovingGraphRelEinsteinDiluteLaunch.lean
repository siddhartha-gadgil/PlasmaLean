/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinDiluteLaunchJumps

/-! # Physical release of the recorded diluted pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Device

open Bath.Burn.Rel.Einstein Grey

variable {τ b c a Λ : ℝ} {d : Device τ b}
open LaunchSI

/-- Physical launch at the true permeability. This statement uses a
specified magnetic representative for the traces and periods. -/
structure DiluteLaunch (d : Device τ b) (a Λ : ℝ) (B : Space → Space)
    (p : 0 < size a Λ) : Prop where
  field : B = d.launchField a Λ
  winding : d.DiluteWinding p
  periods : d.DilutePeriods a Λ B
  pressure : ∀ {c : ℝ} (x : Zone d.a c 1) (y : Zone d.a c 0.9), DiluteJumps x y a Λ
  traces : ∀ q : AnglePoint,
    let u := size a Λ • torusMap d.v.R d.v.z q
    let v := size a Λ • torusMap d.v.S d.v.w q
    B u = side a Λ d.v.G u ∧ B v = side a Λ (d.H + d.v.correction.Y) v
  equilibrium : Equilibrium (d.physicalTubes p)ᶜ (permeability Gyro.epsVac)
    (d.launchPressure a Λ) B
  vessel : Equilibrium (DiluteMaxwell.vessel a Λ d.W) (permeability Gyro.epsVac)
    (d.launchPressure a Λ) B
  beta : let μ := permeability Gyro.epsVac
         let Ω := Dilation.back (size a Λ) ⁻¹' core d.v.S d.v.w
         let P := d.launchPressure a Λ
         PositiveVolumeBeta μ Ω P B ∧
         0 < volumeBeta μ Ω P B ∧
         volumeBeta μ Ω P B = volumeBeta pulsePermeability (core d.v.S d.v.w)
           (d.v.pressure 512696.52288 461426.870592) (d.v.field d.H)

theorem reference_launch (d : Device τ b) (ha : 0 < a) (pl : 0 < Λ) :
    d.DiluteLaunch a Λ (d.launchField a Λ) (size_pos ha pl) := by
  have w := d.dilute_winding ha pl
  obtain ⟨bal,β⟩ := d.launch_balance ha pl
  exact ⟨rfl,w,d.dilute_periods ha pl,fun x y => dilute_jumps x y ha pl,
    d.launch_traces ha pl,w.balance,bal,β⟩

variable {tol : ℝ} {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    {r : MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s rate d.W C Λ tol}

/-- The canonical field used by the physical Maxwell law realizes the
same winding, sheet periods and pressure balance, including sheet values. -/
theorem realized_launch (ha : 0 < a) (pl : 0 < Λ) (k : r.Canonical) :
    d.DiluteLaunch a Λ (DiluteMaxwell.magnetic a r 0) (size_pos ha pl) := by
  rw [(canonical_release ha k).2]
  exact d.reference_launch ha pl

theorem DiluteLaunch.ceiling {M : ℝ} {B : Space → Space} {p : 0 < size a Λ}
    (j : d.DiluteLaunch a Λ B p)
    (h : ∀ z, ‖d.launchField a Λ z‖ < M ∧ ‖d.incidentField a Λ z‖ < M ∧
        ‖d.launchField a Λ z - d.incidentField a Λ z‖ < M) :
    let H := volumeField (permeability Gyro.epsVac) (d.physicalCurrent p)
    ∀ z, ‖B z‖ < M ∧ ‖H z‖ < M ∧ ‖B z - H z‖ < M := by
  rw [j.field,j.winding.field]
  exact h

end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
