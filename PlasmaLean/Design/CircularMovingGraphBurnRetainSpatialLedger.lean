/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnRetainSpatialMargin

/-! # Signed balances and spatial accounting for retained helium -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Retain

open MeasureTheory Set Fields Filter
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Bosch PlasmaLean.Contract
open Operating hiding Layer I species history region limits performance local_profile transport
  SpatialErrors SpatialLedger spatial_transfer spatial_family
open scoped NNReal

variable {T : ℝ} {hT : T ∈ Icc 15 15.01} {a : Layer T hT 0.01}
    {b : Layer T hT 0.009} {g : Geometry} {h : PulseHistory 10} {ρ : ℝ}

/-- The full-device label lies in the range of positive control volumes. -/
theorem full_cut : (1:ℝ) ∈ Ioc (0:ℝ) 1 := right_mem_Ioc.mpr one_pos

/-- A measured nonnegative source on nested cuts. -/
structure NestedRate (f : ℝ → ℝ → ℝ) : Prop where
  nonneg : ∀ r ∈ Ioc (0:ℝ) 1, ∀ t ∈ I, 0 ≤ f r t
  mono : ∀ t ∈ I, MonotoneOn (fun r => f r t) (Ioc (0:ℝ) 1)

/-- Nested volume integrals of a common nonnegative density have this property. -/
theorem NestedRate.of_integral {f} (p : PositiveInput f) : NestedRate f := by
  refine ⟨fun _ hr _ ht => (p.bound hr ht).1,?_⟩
  intro t ht r hr u hu le
  obtain ⟨μ,U,w,m,i,n,e⟩ := p t ht
  change f r t ≤ f u t
  rw [(e r hr).2,(e u hu).2]
  exact setIntegral_mono_set (i.mono_set (m hu full_cut hu.2)) (ae_restrict_of_ae n)
    (Filter.Eventually.of_forall (fun _ hx => m hr hu le hx))

/-- Each individual rate is bounded by the same history at the outer label. -/
theorem NestedRate.bound {f} (p : NestedRate f) {r t}
    (hr : r ∈ Ioc (0:ℝ) 1) (ht : t ∈ I) : f r t ∈ Icc 0 (f 1 t) :=
  ⟨p.nonneg r hr t ht,p.mono t ht hr full_cut hr.2⟩

/-- Exact thermal and particle identities for every cut individually.
Both heat and particle transport are signed. -/
structure CutBalances (h : PulseHistory 10) : Prop where
  heat : ∀ r ∈ Ioc (0:ℝ) 1, ∀ t ∈ I,
    (h.volume r).energy t = (h.volume r).energy 0 + (h.volume r).remainingHeat t -
      (h.volume r).neoEnergy t
  particles : ∀ r ∈ Ioc (0:ℝ) 1, ∀ t ∈ I, ∀ i,
    let p := (h.volume r).species i
    p.inventory t = p.inventory 0 + (h.volume r).remainingParticles i t - p.neoParticles.total t

/-- Sufficient laboratory-frame equations on a single cut. The thermal ledger excludes
fast helium. The sink includes fuel kinetic loss and controller cooling, while radiation
is charged separately. The signed drift corrects for the measured directed energy. -/
structure LabBalance (v : PulseVolume 10) : Prop where
  energy : ∃ lab bulk : ℝ → ℝ, ∃ flux work sink drift : PulseRate 10,
    (∀ t ∈ I, v.energy t = lab t - bulk t) ∧
    (∀ t ∈ I, bulk t - bulk 0 = drift.total t) ∧
    (∀ t ∈ I, lab t - lab 0 = v.aux.total t + v.alphaDep.total t -
      v.radiation.total t - sink.total t - flux.total t + work.total t) ∧
    (∀ t ∈ I, v.otherLoss.total t + v.neoEnergy t +
        PulseSpecies.sum (fun i => (v.species i).turbulentHeat.total t) =
      sink.total t + flux.total t - work.total t + drift.total t)
  number : ∀ i, ∃ flux : PulseRate 10,
    (∀ t ∈ I, (v.species i).inventory t - (v.species i).inventory 0 =
      (v.species i).otherSource.total t - i.burned (v.fusion.total t) - flux.total t) ∧
    (∀ t ∈ I, (v.species i).outwardRate t = flux.rate t)

/-- Convert lab measurements to the exact prefix identities, with zero external fueling. -/
theorem CutBalances.of_lab (lab : ∀ r ∈ Ioc (0:ℝ) 1, LabBalance (h.volume r))
    (fuel : ∀ r ∈ Ioc (0:ℝ) 1, ∀ t ∈ I, ∀ i, ((h.volume r).species i).fueling.rate t = 0) :
    CutBalances h := by
  constructor
  · intro r hr
    obtain ⟨k,b,f,w,s,d,e,u,c,p⟩ := (lab r hr).energy
    exact thermal_prefix _ k b f w s d e u c p
  · intro r hr t ht i
    obtain ⟨f,e,p⟩ := (lab r hr).number i
    exact number_prefix _ i f e p (fun u hu => fuel r hr u hu i) t ht

/-- The initial D and T numbers each equal half the electron count. -/
def launchShare : PulseSpecies → ℝ
  | .electron => 1
  | _ => 1/2

/-- Exact data for a spatial history with no auxiliary input, fueling or exhaust.
The outer boundary is sealed for the three measured species. The contract has no
independent helium variable. Helium retention and the physical interpretation of
the measurements still require the kinetic model. The wall is supplied separately. -/
structure SpatialLedger (g : Geometry) (ρ : ℝ) (h : PulseHistory 10) : Prop
    extends CutBalances h where
  alpha : NestedRate (fun r t => (h.volume r).alphaDep.rate t)
  radiation : NestedRate (fun r t => (h.volume r).radiation.rate t)
  fusion : NestedRate (fun r t => (h.volume r).fusion.rate t)
  auxiliary : ∀ r ∈ Ioc (0:ℝ) 1, ∀ t ∈ I, (h.volume r).aux.rate t = 0
  fueling : ∀ r ∈ Ioc (0:ℝ) 1, ∀ t ∈ I, ∀ i, ((h.volume r).species i).fueling.rate t = 0
  other : ∀ r ∈ Ioc (0:ℝ) 1, ∀ t ∈ I, ∀ i, ((h.volume r).species i).otherSource.rate t = 0
  sealed : ∀ t ∈ I, ∀ i, ((h.volume 1).species i).outwardRate t = 0
  initial : ∀ i, ((h.volume 1).species i).inventory 0 = launchShare i * g.count ρ
  startup : (h.startupAbsorbed : ℝ) =
    50*Fusion.keV*((h.volume 1).species .electron).inventory 0
  plant : ∃ p : Plant, p.Safe ∧ h.wallTemperature = p.temp ∧ h.wallHeatFlux = p.flux ∧
    h.drawnCycleElectric = p.drawn ∧ h.grossCycleElectric = 0

/-- A rate vanishing during the pulse contributes nothing to any prefix. -/
theorem zero_prefix {p : PulseRate 10} (z : ∀ s ∈ I, p.rate s = 0)
    {t} (ht : t ∈ I) : p.total t = 0 := by
  apply le_antisymm
  · simpa only [PulseRate.total_const,mul_zero] using
      p.total_mono (.const 10 0) (fun s hs => (z s hs).le) ht
  · simpa only [PulseRate.total_const,mul_zero] using
      (PulseRate.const 10 0).total_mono p (fun s hs => (z s hs).ge) ht

/-- The enclosing cut loses precisely one D and one T per event and keeps its electrons. -/
theorem SpatialLedger.counts (l : SpatialLedger g ρ h) {t} (ht : t ∈ I) (i : PulseSpecies) :
    ((h.volume 1).species i).inventory t =
      launchShare i * g.count ρ - i.burned (h.fusion.total t) := by
  let p := (h.volume 1).species i
  have z : (pair 1 1 p.neoParticles p.otherParticles).total t = 0 := by
    apply zero_prefix _ ht
    intro s hs
    change 1*p.neoParticles.rate s + 1*p.otherParticles.rate s = 0
    rw [one_mul,one_mul]
    exact l.sealed s hs i
  rw [pair_total _ _ _ _ ht,one_mul,one_mul] at z
  have u := zero_prefix (p := p.fueling) (fun s hs => l.fueling 1 full_cut s hs i) ht
  have v := zero_prefix (p := p.otherSource) (fun s hs => l.other 1 full_cut s hs i) ht
  rw [l.particles 1 full_cut t ht i,l.initial i,PulseVolume.remainingParticles]
  change _ + (p.fueling.total t + p.otherSource.total t - i.burned (h.fusion.total t) -
    p.otherParticles.total t) - p.neoParticles.total t = _
  linarith only [u,v,z]

/-- Startup is paid on the occupied count. -/
theorem SpatialLedger.preparation (l : SpatialLedger g ρ h) :
    (h.startupAbsorbed : ℝ) = 50*Fusion.keV*g.count ρ := by
  rw [l.startup,l.initial,launchShare,one_mul]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Retain
