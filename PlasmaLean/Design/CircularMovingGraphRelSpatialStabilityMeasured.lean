/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityLedger

/-! # Control volumes budgeted at their measured launch inventories -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

open Pulse SheetRun
namespace Stability

open Contract
open Burn.Operating hiding Layer I species history region limits performance local_profile transport
  SpatialErrors SpatialLedger spatial_transfer spatial_family
open Retain

variable {a b : Reference} {g : Geometry} {h : PulseHistory 10} {ρ : ℝ}

/-- The same exact nested balances with no prescribed isotope split
or electron launch number. Startup is charged at a predetermined
50 keV per measured initial electron. -/
structure MeasuredLedger (h : PulseHistory 10) : Prop
    extends CutBalances h where
  alpha : NestedRate (fun r t => (h.volume r).alphaDep.rate t)
  radiation : NestedRate (fun r t => (h.volume r).radiation.rate t)
  fusion : NestedRate (fun r t => (h.volume r).fusion.rate t)
  auxiliary : ∀ r ∈ Ioc (0:ℝ) 1, ∀ t ∈ I, (h.volume r).aux.rate t = 0
  fueling : ∀ r ∈ Ioc (0:ℝ) 1, ∀ t ∈ I, ∀ i, ((h.volume r).species i).fueling.rate t = 0
  other : ∀ r ∈ Ioc (0:ℝ) 1, ∀ t ∈ I, ∀ i, ((h.volume r).species i).otherSource.rate t = 0
  sealed : ∀ t ∈ I, ∀ i, ((h.volume 1).species i).outwardRate t = 0
  startup : (h.startupAbsorbed : ℝ) =
    50*Fusion.keV*((h.volume 1).species .electron).inventory 0
  plant : ∃ p : Plant, p.Safe ∧ h.wallTemperature = p.temp ∧ h.wallHeatFlux = p.flux ∧
    h.drawnCycleElectric = p.drawn ∧ h.grossCycleElectric = 0

/-- The original ledger implies this more general accounting rule. -/
theorem measured_of_fixed (l : SpatialLedger g ρ h) : MeasuredLedger h :=
  ⟨l.toCutBalances,l.alpha,l.radiation,l.fusion,l.auxiliary,l.fueling,l.other,l.sealed,
    l.startup,l.plant⟩

/-- The enclosing cut loses precisely one D and one T per event and keeps its electrons. -/
theorem MeasuredLedger.counts (l : MeasuredLedger h) {t} (ht : t ∈ I) (i : PulseSpecies) :
    ((h.volume 1).species i).inventory t =
      ((h.volume 1).species i).inventory 0 - i.burned (h.fusion.total t) := by
  let p := (h.volume 1).species i
  have z : (Burn.Operating.pair 1 1 p.neoParticles p.otherParticles).total t = 0 := by
    apply zero_prefix _ ht
    intro s hs
    change 1*p.neoParticles.rate s + 1*p.otherParticles.rate s = 0
    rw [one_mul,one_mul]
    exact l.sealed s hs i
  rw [pair_total _ _ _ _ ht,one_mul,one_mul] at z
  have u := zero_prefix (p := p.fueling) (fun s hs => l.fueling 1 full_cut s hs i) ht
  have v := zero_prefix (p := p.otherSource) (fun s hs => l.other 1 full_cut s hs i) ht
  rw [l.particles 1 full_cut t ht i,PulseVolume.remainingParticles]
  change _ + (p.fueling.total t + p.otherSource.total t - i.burned (h.fusion.total t) -
    p.otherParticles.total t) - p.neoParticles.total t = _
  linarith only [u,v,z]

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
