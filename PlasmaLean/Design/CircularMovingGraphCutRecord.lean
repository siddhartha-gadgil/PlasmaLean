/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutLedgerSeal

/-! # Measured histories from local balance laws -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace Cuts

open Burn.Operating Bath.Burn Bath.Burn.Retain



variable {A O B E W D K : Set Space} {M : ℝ} {U : ℝ → Set Space} {s : Signals}

structure Timed (U : ℝ → Set Space) (s : Signals) : Prop where
  fusion : ∀ r ∈ Ioc (0:ℝ) 1, IntervalIntegrable (mass (U r) s.fusion) volume 0 10
  alpha : ∀ r ∈ Ioc (0:ℝ) 1, IntervalIntegrable (mass (U r) s.alpha) volume 0 10
  radiation : ∀ r ∈ Ioc (0:ℝ) 1, IntervalIntegrable (mass (U r) s.radiation) volume 0 10
  sink : ∀ r ∈ Ioc (0:ℝ) 1, IntervalIntegrable (mass (U r) s.sink) volume 0 10
  work : ∀ r ∈ Ioc (0:ℝ) 1, IntervalIntegrable (mass (U r) s.work) volume 0 10

structure Recorded (U : ℝ → Set Space) (s : Signals) (bulk : ℝ → ℝ → ℝ)
    (h : PulseHistory 10) : Prop where
  meter : ∀ r ∈ Ioc (0:ℝ) 1, Meter (U r) s (h.volume r)
  heat : ∀ r ∈ Ioc (0:ℝ) 1, ∀ t ∈ Retain.I,
    (h.volume r).energy t = mass (U r) s.lab t - bulk r t
  particles : ∀ r ∈ Ioc (0:ℝ) 1, ∀ t ∈ Retain.I, ∀ i,
    ((h.volume r).species i).inventory t = mass (U r) (s.count i) t
  fusion : ∀ r ∈ Ioc (0:ℝ) 1, ∀ t ∈ Retain.I, (h.volume r).fusion.rate t = mass (U r) s.fusion t
  dep : ∀ r ∈ Ioc (0:ℝ) 1, ∀ t ∈ Retain.I, (h.volume r).alphaDep.rate t = mass (U r) s.alpha t

/-- Flux, work and correction are signed. The combined transport convention
places them in otherLoss and records the full current in otherParticles. -/
private def build (s : Signals) (D Z : Set Space) (m : ℝ → PulseSpecies → Moment)
    (bulk : ℝ → ℝ) (f a rad sink flux work drift : PulseRate 10)
    (current : PulseSpecies → PulseRate 10) : PulseVolume 10 where
  species i := {
    density := fun t => (m t i).density Z
    temperature := fun t => (m t i).temperature Z
    inventory := mass D (s.count i)
    fueling := .const 10 0
    otherSource := .const 10 0
    neoParticles := .const 10 0
    otherParticles := current i
    neoHeat := .const 10 0
    turbulentHeat := .const 10 0 }
  energy := fun t => mass D s.lab t - bulk t
  fusion := f
  aux := .const 10 0
  alphaDep := a
  radiation := rad
  otherLoss := pair 1 1 (pair 1 1 sink flux) (pair (-1) 1 work drift)

private theorem metered {D : Set Space} (s : Signals) (Z : Set Space)
    (m : ℝ → PulseSpecies → Moment) (bulk : ℝ → ℝ)
    (f a rad sink flux work drift : PulseRate 10) (current : PulseSpecies → PulseRate 10)
    (ef : f.rate = mass D s.fusion) (ea : a.rate = mass D s.alpha)
    (er : rad.rate = mass D s.radiation) (ey : sink.rate = mass D s.sink)
    (ew : work.rate = mass D s.work)
    (dr : ∀ t ∈ Retain.I, bulk t - bulk 0 = drift.total t)
    (tf : Trace D s.flux flux) (tc : ∀ i, Trace D (s.current i) (current i)) :
    Meter D s (build s D Z m bulk f a rad sink flux work drift current) := by
  refine ⟨fun t _ => congrFun ea t,fun t _ => congrFun er t,fun t _ => congrFun ef t,
    fun _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,?_,
    flux,work,sink,drift,bulk,tf,fun _ _ => rfl,dr,fun t _ => congrFun ew t,
    fun t _ => congrFun ey t,?_⟩
  · intro i
    have e : pair 1 1 (.const 10 0) (current i) = current i := by
      exact (by cases current i; simp [pair,PulseRate.const])
    exact e.symm ▸ tc i
  intro t ht
  simp only [build,PulseVolume.neoEnergy,PulseSpecies.sum,PulseRate.total_const,
    pair_total _ _ _ _ ht]
  ring


/-- The electric diagnostic can be supplied independently. At radius zero
the annular profile remains defined even though no positive-cut ledger is required. -/
theorem record (n : Nested A O E B U) (sub : E ⊆ W) (l : Laws A O E W M s)
    (rates : Timed U s) (cp : IsCompact K) (inside : K ⊆ E)
    (off : ∀ i, ∀ t ∈ Retain.I, ∀ᵐ x ∂volume, x ∉ K → s.current i t x = 0)
    (bulk : ℝ → ℝ → ℝ)
    (primitive : ∀ r ∈ Ioc (0:ℝ) 1, ∃ p : PulseRate 10,
      ∀ t ∈ Retain.I, bulk r t - bulk r 0 = p.total t)
    (m : ℝ → PulseSpecies → Moment) (L : ℝ) (electric : ℝ → ℝ → ℝ)
    {p : Plant} (safe : p.Safe) :
    ∃ h, Recorded U s bulk h ∧ h.radialElectricField = electric ∧ ProfileReadout h U L m ∧
      Retain.SpatialLedger n.geometry (occupied O E) h := by
  have local_cut (r : ℝ) : ∃ v : PulseVolume 10,
      (∀ t i, (v.species i).density t = (m t i).density (annulus U L r)) ∧
      (∀ t i, (v.species i).temperature t = (m t i).temperature (annulus U L r)) ∧
      (∀ t, v.energy t = mass (U r) s.lab t - bulk r t) ∧
      (r ∈ Ioc (0:ℝ) 1 → Meter (U r) s v) ∧
      (r = 1 → ∀ t i, (v.species i).outwardRate t = 0) := by
    let z := PulseRate.const 10 0
    by_cases hr : r ∈ Ioc (0:ℝ) 1
    · have reg := n.reg r (Ioc_subset_Icc_self hr)
      have sw := (n.sub_E (Ioc_subset_Icc_self hr)).trans sub
      obtain ⟨flux,tf,_⟩ := l.heat.rate reg sw
      obtain ⟨drift,dr⟩ := primitive r hr
      have currents (i : PulseSpecies) : ∃ a : PulseRate 10, Trace (U r) (s.current i) a ∧
          (r = 1 → a = z) := by
        by_cases e : r = 1
        · refine ⟨z,?_,fun _ => rfl⟩
          rw [e,n.last]
          exact no_flux n.reg_E cp inside (off i)
        obtain ⟨a,ha,_⟩ := (l.number i).rate reg sw
        exact ⟨a,ha,fun h => (e h).elim⟩
      choose current tc zero using currents
      refine ⟨build s (U r) (annulus U L r) m (bulk r) ⟨_,rates.fusion r hr⟩
        ⟨_,rates.alpha r hr⟩ ⟨_,rates.radiation r hr⟩ ⟨_,rates.sink r hr⟩ flux
        ⟨_,rates.work r hr⟩ drift current,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl,
        fun _ => metered _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl dr tf tc,?_⟩
      intro e t i
      simp [build,PulseSpeciesHistory.outwardRate,zero i e,z,PulseRate.const]
    exact ⟨build s (U r) (annulus U L r) m (bulk r) z z z z z z z (fun _ => z),
      fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl,fun h => (hr h).elim,
      fun _ _ _ => by simp [build,PulseSpeciesHistory.outwardRate,z,PulseRate.const]⟩
  choose v den temp heat met sealedCut using local_cut
  have read := fun r hr => met r hr
  have pos : 0 ≤ ((v 1).species .electron).inventory 0 := by
    rw [(read 1 Retain.full_cut).count 0 (by norm_num) .electron,
      n.launch_integral (l.launch .electron),launchShare,one_mul]
    exact (Retain.design_count_pos n.geometry
      ⟨n.geometry.inner.trans n.occupied_mem.1,n.occupied_mem.2⟩).le
  let h : PulseHistory 10 := {
    volume := v
    radialElectricField := electric
    startupAbsorbed := ⟨50*Fusion.keV*((v 1).species .electron).inventory 0,
      mul_nonneg (mul_nonneg (by norm_num) joule.le) pos⟩
    grossCycleElectric := 0
    drawnCycleElectric := p.drawn
    wallTemperature := p.temp
    wallHeatFlux := p.flux }
  exact ⟨h,⟨read,fun r _ t _ => heat r t,fun r hr => (read r hr).count,
    fun r hr => (read r hr).fusion,fun r hr => (read r hr).alpha⟩,rfl,
    ⟨fun r _ t _ i => den r t i,fun r _ t _ i => temp r t i⟩,
    ledger n sub l read (fun t _ i => sealedCut 1 rfl t i) rfl safe rfl rfl rfl rfl⟩


/-- Single spacetime integrability assumption for each measured power,
independent of the choice or regularity of the cuts. -/
def Spacetime (E : Set Space) (f : ℝ → Space → ℝ) :=
  IntegrableOn (Function.uncurry f) (Retain.I ×ˢ E) (volume.prod volume)

theorem Spacetime.cut {f : ℝ → Space → ℝ} (a : Spacetime E f) (sub : D ⊆ E) :
    IntervalIntegrable (mass D f) volume 0 10 := by
  have b := IntegrableOn.mono_set a (prod_mono
    (show Ioc (0:ℝ) 10 ⊆ Retain.I from Ioc_subset_Icc_self) sub)
  rw [IntegrableOn,← Measure.prod_restrict] at b
  rw [intervalIntegrable_iff,uIoc_of_le (by norm_num : (0:ℝ) ≤ 10)]
  exact b.integral_prod_left

theorem Timed.of_spacetime (n : Nested A O E B U)
    (f : Spacetime E s.fusion) (a : Spacetime E s.alpha)
    (r : Spacetime E s.radiation) (y : Spacetime E s.sink) (w : Spacetime E s.work) :
    Timed U s := by
  have cut := fun r (hr : r ∈ Ioc (0:ℝ) 1) => n.sub_E (Ioc_subset_Icc_self hr)
  exact ⟨fun _ hr => f.cut (cut _ hr),fun _ hr => a.cut (cut _ hr),
    fun _ hr => r.cut (cut _ hr),fun _ hr => y.cut (cut _ hr),fun _ hr => w.cut (cut _ hr)⟩

end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
