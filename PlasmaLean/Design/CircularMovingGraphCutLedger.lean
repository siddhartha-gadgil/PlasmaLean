/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutFluxTrace
public import PlasmaLean.Design.CircularMovingGraphBurnRetainSpatialLedger
public import PlasmaLean.Design.CircularMovingGraphCutInventory

/-! # Sharp thermal and particle ledgers from smooth local balance -/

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

variable {A O E B W D : Set Space} {U : ℝ → Set Space} {M : ℝ}
    {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space}

theorem Balance.trace_total (b : Balance W 10 M ρ S J) (d : Regular D) (sub : D ⊆ W)
    {p : PulseRate 10} (trace : Trace D J p) {t : ℝ} (ht : t ∈ Retain.I) :
    mass D ρ t - mass D ρ 0 = (∫ u in (0:ℝ)..t, mass D S u) - p.total t := by
  let K := 2+|t-0|
  have pk : 0 < K := by unfold K; positivity
  have pm := b.pos
  have eq : p.total t = exported D ρ S t := by
    by_contra ne
    let z := |p.total t - exported D ρ S t|
    have pz : 0 < z := abs_pos.mpr (sub_ne_zero.mpr ne)
    let ε := z/(2*(1+K*M))
    have pe : 0 < ε := by unfold ε; positivity
    obtain ⟨g,c,k,s,v,e,_,w⟩ := trace ε pe
    have l := w 0 (by norm_num) t ht
    change |p.total t + _| < ε at l
    have h := (b.approx d sub c k s v (by norm_num : (0:ℝ) ∈ Icc (0:ℝ) 10) ht).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e.le pm) pk.le)
    rw [show exported D ρ S 0 = 0 by simp [exported],sub_zero] at h
    have zz : z ≤ ε + K*(M*ε) := by
      unfold z
      rw [abs_lt] at l
      rw [abs_le] at h ⊢
      unfold K
      constructor <;> linarith
    have eqe : ε*(2*(1+K*M)) = z := div_mul_cancel₀ _ (by positivity)
    linarith
  rw [eq,exported]
  ring

theorem Nested.launch_integral (n : Nested A O E B U) {i : PulseSpecies}
    (e : ρ 0 =ᵐ[volume.restrict E] O.indicator (nominal A (launchShare i) (launchShare i))) :
    mass (U 1) ρ 0 = launchShare i * n.geometry.count (occupied O E) := by
  rw [mass,n.last,integral_congr_ae e,setIntegral_indicator n.reg_O.op.measurableSet,
    inter_eq_self_of_subset_right n.sub_O]
  have j := n.nominal_integral n.occupied_cut (launchShare i) (launchShare i)
  rw [show U (occupied O E) = O from n.second] at j
  rw [j,Geometry.count]
  ring


/-- Spatial densities in physical units. The signed sink includes all
nonradiative removal, and work may have either sign. -/
structure Signals where
  fusion : ℝ → Space → ℝ
  alpha : ℝ → Space → ℝ
  radiation : ℝ → Space → ℝ
  sink : ℝ → Space → ℝ
  work : ℝ → Space → ℝ
  lab : ℝ → Space → ℝ
  flux : ℝ → Space → Space
  count : PulseSpecies → ℝ → Space → ℝ
  current : PulseSpecies → ℝ → Space → Space

def Signals.heating (s : Signals) (t : ℝ) (x : Space) :=
  s.alpha t x - s.radiation t x - s.sink t x + s.work t x

def Signals.consumption (s : Signals) (i : PulseSpecies) (t : ℝ) (x : Space) :=
  -i.burned (s.fusion t x)

structure Output (E : Set Space) (f : ℝ → Space → ℝ) : Prop where
  int : ∀ t ∈ Retain.I, IntegrableOn (f t) E
  pos : ∀ t ∈ Retain.I, ∀ᵐ x ∂volume, 0 ≤ f t x

structure Laws (A O E W : Set Space) (M : ℝ) (s : Signals) : Prop where
  heat : Balance W 10 M s.lab s.heating s.flux
  number : ∀ i, Balance W 10 M (s.count i) (s.consumption i) (s.current i)
  release : Output E s.fusion
  dep : Output E s.alpha
  rad : Output E s.radiation
  sink : ∀ t ∈ Retain.I, IntegrableOn (s.sink t) E
  work : ∀ t ∈ Retain.I, IntegrableOn (s.work t) E
  launch : ∀ i, s.count i 0 =ᵐ[volume.restrict E]
    O.indicator (nominal A (launchShare i) (launchShare i))

/-- The correction from lab to measured heat can include directed kinetic
energy and a relativistic correction. It is specified by a time primitive.
No equality of transported inventories is assumed. -/
structure Meter (D : Set Space) (s : Signals) (v : PulseVolume 10) : Prop where
  alpha : ∀ t ∈ Retain.I, v.alphaDep.rate t = mass D s.alpha t
  rad : ∀ t ∈ Retain.I, v.radiation.rate t = mass D s.radiation t
  fusion : ∀ t ∈ Retain.I, v.fusion.rate t = mass D s.fusion t
  aux : ∀ t ∈ Retain.I, v.aux.rate t = 0
  fuel : ∀ t ∈ Retain.I, ∀ i, (v.species i).fueling.rate t = 0
  other : ∀ t ∈ Retain.I, ∀ i, (v.species i).otherSource.rate t = 0
  count : ∀ t ∈ Retain.I, ∀ i, (v.species i).inventory t = mass D (s.count i) t
  outward : ∀ i, Trace D (s.current i) (pair 1 1 (v.species i).neoParticles (v.species i).otherParticles)
  thermal : ∃ flux work sink drift : PulseRate 10, ∃ bulk : ℝ → ℝ,
    Trace D s.flux flux ∧
    (∀ t ∈ Retain.I, v.energy t = mass D s.lab t - bulk t) ∧
    (∀ t ∈ Retain.I, bulk t - bulk 0 = drift.total t) ∧
    (∀ t ∈ Retain.I, work.rate t = mass D s.work t) ∧
    (∀ t ∈ Retain.I, sink.rate t = mass D s.sink t) ∧
    (∀ t ∈ Retain.I, v.otherLoss.total t + v.neoEnergy t +
        PulseSpecies.sum (fun i => (v.species i).turbulentHeat.total t) =
      sink.total t + flux.total t - work.total t + drift.total t)


variable {s : Signals} {v : PulseVolume 10}

private theorem cut_congr {t : ℝ} (ht : t ∈ Retain.I) {f g : ℝ → ℝ}
    (eq : ∀ u ∈ Retain.I, f u = g u) :
    (∫ u in (0:ℝ)..t, f u) = ∫ u in (0:ℝ)..t, g u :=
  intervalIntegral.integral_congr (fun u hu =>
    eq u (uIcc_subset_Icc (by norm_num : (0:ℝ) ∈ Icc (0:ℝ) 10) ht hu))

theorem Meter.lab (m : Meter D s v) (l : Laws A O E W M s) (d : Regular D)
    (sub : D ⊆ E) (w : E ⊆ W) : LabBalance v := by
  constructor
  · obtain ⟨f,k,y,r,b,h,e,z,kw,yw,part⟩ := m.thermal
    refine ⟨mass D s.lab,b,f,k,y,r,e,z,?_,part⟩
    intro t ht
    rw [l.heat.trace_total d (sub.trans w) h ht,Retain.zero_prefix m.aux ht]
    have a := cut_congr ht (f := mass D s.heating)
      (g := fun u => v.alphaDep.rate u - v.radiation.rate u - y.rate u + k.rate u) (by
        intro u hu
        rw [m.alpha _ hu,m.rad _ hu,kw _ hu,yw _ hu]
        have i := (l.dep.int u hu).mono_set sub
        have j := (l.rad.int u hu).mono_set sub
        have x := (l.sink u hu).mono_set sub
        have q := (l.work u hu).mono_set sub
        unfold mass Signals.heating
        erw [integral_add ((i.sub j).sub x) q,integral_sub (i.sub j) x,integral_sub i j])
    have i := v.alphaDep.intervalIntegrable_prefix ht
    have j := v.radiation.intervalIntegrable_prefix ht
    have x := y.intervalIntegrable_prefix ht
    have q := k.intervalIntegrable_prefix ht
    rw [a,intervalIntegral.integral_add ((i.sub j).sub x) q,intervalIntegral.integral_sub (i.sub j) x,
      intervalIntegral.integral_sub i j]
    unfold PulseRate.total
    ring
  intro i
  let f := pair 1 1 (v.species i).neoParticles (v.species i).otherParticles
  refine ⟨f,?_,fun t _ => by simp [PulseSpeciesHistory.outwardRate,f,pair]⟩
  intro t ht
  rw [m.count _ ht,m.count _ (by norm_num), (l.number i).trace_total d (sub.trans w) (m.outward i) ht,
    Retain.zero_prefix (p := (v.species i).otherSource) (fun u hu => m.other u hu i) ht]
  have a := cut_congr ht (f := mass D (s.consumption i))
    (g := fun u => -i.burned (v.fusion.rate u)) (by
      intro u hu
      rw [m.fusion _ hu]
      cases i <;> simp [mass,Signals.consumption,PulseSpecies.burned,integral_neg,integral_div])
  rw [a]
  cases i <;> simp [PulseSpecies.burned,intervalIntegral.integral_div,PulseRate.total,f]


theorem Output.nested {f : ℝ → Space → ℝ} {v : ℝ → ℝ → ℝ}
    (o : Output E f) (n : Nested A O E B U)
    (e : ∀ r ∈ Ioc (0:ℝ) 1, ∀ t ∈ Retain.I, v r t = mass (U r) f t) :
    NestedRate v := by
  refine NestedRate.of_integral ?_
  intro t ht
  obtain ⟨μ,Z,w,m,i,b,h⟩ := n.positive_input o.int o.pos t ht
  exact ⟨μ,Z,w,m,i,b,fun r hr => ⟨(h r hr).1,(e r hr t ht).trans (h r hr).2⟩⟩

theorem ledger (n : Nested A O E B U) (sub : E ⊆ W) (l : Laws A O E W M s)
    {h : PulseHistory 10} (read : ∀ r ∈ Ioc (0:ℝ) 1, Meter (U r) s (h.volume r))
    (sealed : ∀ t ∈ Retain.I, ∀ i, ((h.volume 1).species i).outwardRate t = 0)
    (startup : (h.startupAbsorbed : ℝ) =
      50*Fusion.keV*((h.volume 1).species .electron).inventory 0)
    {p : Plant} (safe : p.Safe) (temp : h.wallTemperature = p.temp)
    (flux : h.wallHeatFlux = p.flux) (draw : h.drawnCycleElectric = p.drawn)
    (out : h.grossCycleElectric = 0) :
    Retain.SpatialLedger n.geometry (occupied O E) h := by
  have fuel := fun r hr => (read r hr).fuel
  have lab := fun r hr => (read r hr).lab l (n.reg _ (Ioc_subset_Icc_self hr))
    (n.sub_E (Ioc_subset_Icc_self hr)) sub
  refine ⟨CutBalances.of_lab lab fuel,l.dep.nested n (fun r hr => (read r hr).alpha),
    l.rad.nested n (fun r hr => (read r hr).rad),l.release.nested n (fun r hr => (read r hr).fusion),
    fun r hr => (read r hr).aux,fuel,fun r hr => (read r hr).other,sealed,?_,startup,
    p,safe,temp,flux,draw,out⟩
  intro i
  exact ((read 1 Retain.full_cut).count 0 (by norm_num) i).trans (n.launch_integral (l.launch i))

end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
