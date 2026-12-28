/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialQuantified

/-! # Signed transport on a measured cut over any time window -/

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



namespace Cuts

variable {A O B E : Set Space} {U : ℝ → Set Space} {n : Nested A O E B U} {s : Signals}
  {f : Thermal} {k : Finset (Fin 3 → ℤ)} {L : ℝ} {d : ℝ → ℝ → ℝ} {h : PulseHistory 10}
  {r : ℝ}

/-- Flux integrated from the first reading to the second. -/
def between (p : PulseRate 10) (a b : ℝ) : ℝ := p.total b - p.total a

/-- The signed current through a cut is determined by the actual populations
and accepted reactions. There is no choice of a neoclassical fraction in this
statement. The floor gives an upper bound on the total signed loss. -/
def ParticleFlow (g : Geometry) (D : Set Space) (s : Signals) (h : PulseHistory 10)
    (r : ℝ) (i : PulseSpecies) : Prop :=
  ∃ j : PulseRate 10, Trace D (s.current i) j ∧
    ∀ a ∈ Retain.I, ∀ b ∈ Retain.I,
      let left := mass D (s.count i) a - consumed i (between (PulseEvents.count h r) a b)
      between j a b = left - mass D (s.count i) b ∧
      between j a b ≤ left - (spatialTarget g).inventoryFloor i r b

theorem Passed.particle_flow (p : Passed n s f k L d h) (hr : r ∈ Ioc (0:ℝ) 1)
    (i : PulseSpecies) : ParticleFlow n.geometry (U r) s h r i := by
  have m := p.recorded.meter r hr
  let v := h.volume r
  let j := pair 1 1 (v.species i).neoParticles (v.species i).otherParticles
  have tr : FinitePulseTransport (spatialTarget n.geometry) h := p.performance.1.1
  have q (t : ℝ) (ht : t ∈ Retain.I) :
      j.total t = mass (U r) (s.count i) 0 - mass (U r) (s.count i) t -
        consumed i ((PulseEvents.count h r).total t) := by
    have e := p.ledger.particles r hr t ht i
    dsimp only [PulseVolume.remainingParticles] at e
    rw [zero_prefix (fun _ hu => m.fuel _ hu i) ht,
      zero_prefix (fun _ hu => m.other _ hu i) ht,
      ← PulseEvents.normalized_eq h r, normalized_count] at e
    rw [← m.count t ht i,← m.count 0 (by norm_num [Retain.I]) i]
    unfold j v
    rw [pair_total 1 1 _ _ ht]
    linarith only [e]
  refine ⟨j,m.outward i,?_⟩
  intro a ha b hb
  dsimp only
  have fl := tr.inventory_ge hr hb i
  change ((spatialTarget n.geometry).inventoryFloor i r b : ℝ) ≤ ((h.volume r).species i).inventory b at fl
  rw [m.count b hb i] at fl
  have e : consumed i (between (PulseEvents.count h r) a b) =
      consumed i ((PulseEvents.count h r).total b) -
        consumed i ((PulseEvents.count h r).total a) := by
    cases i <;> simp [consumed,between]
  rw [e]
  unfold between
  constructor <;> linarith only [q b hb,q a ha,fl]

/-- The outward laboratory heat trace, work and other sinks give a single
signed budget once the measured directed energy is removed. -/
def ThermalFlow (g : Geometry) (D : Set Space) (s : Signals) (v : PulseVolume 10)
    (r : ℝ) : Prop :=
  ∃ j w k : PulseRate 10, ∃ bulk : ℝ → ℝ,
    Trace D s.flux j ∧
    (∀ t ∈ Retain.I, w.rate t = mass D s.work t) ∧
    (∀ t ∈ Retain.I, k.rate t = mass D s.sink t) ∧
    (∀ t ∈ Retain.I, v.energy t = mass D s.lab t - bulk t) ∧
    ∀ a ∈ Retain.I, ∀ b ∈ Retain.I,
      let out := between j a b + between k a b - between w a b + (bulk b - bulk a)
      let left := v.energy a + between v.alphaDep a b - between v.radiation a b
      out = left - v.energy b ∧ out ≤ left - (spatialTarget g).energyFloor r b

theorem Passed.thermal_flow (p : Passed n s f k L d h) (hr : r ∈ Ioc (0:ℝ) 1) :
    ThermalFlow n.geometry (U r) s (h.volume r) r := by
  have m := p.recorded.meter r hr
  obtain ⟨j,w,u,z,B,tr,lab,drift,work,sink,e⟩ := m.thermal
  refine ⟨j,w,u,B,tr,work,sink,lab,?_⟩
  let v := h.volume r
  have g (t : ℝ) (ht : t ∈ Retain.I) :
      j.total t + u.total t - w.total t + (B t - B 0) =
        v.energy 0 + v.alphaDep.total t - v.radiation.total t - v.energy t := by
    have q := p.ledger.heat r hr t ht
    unfold PulseVolume.remainingHeat at q
    rw [zero_prefix (fun _ hu => m.aux _ hu) ht] at q
    unfold v
    linarith only [q,drift t ht,e t ht]
  have perf : FinitePulseTransport (spatialTarget n.geometry) h := p.performance.1.1
  intro a ha b hb
  have bound : ((spatialTarget n.geometry).energyFloor r b : ℝ) ≤ (h.volume r).energy b :=
    perf.energy_ge hr hb
  have qa := g a ha
  have qb := g b hb
  unfold v at qa qb
  dsimp only [between]
  constructor <;> linarith only [qa,qb,bound]

end Cuts

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
