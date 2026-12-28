/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityMeasured

/-! # Laboratory cut balances independent of any prescribed launch -/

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

open Contract Cuts Burn.Operating Retain
variable {A O E B W D : Set Space} {U : ℝ → Set Space} {M : ℝ}
  {s : Signals} {v : PulseVolume 10}

/-- The local balance data in `Cuts.Laws`, before fixing initial counts.
None of these include equality to a nominal charge or particle budget. -/
structure Data (E W : Set Space) (M : ℝ) (s : Signals) : Prop where
  heat : Balance W 10 M s.lab s.heating s.flux
  number : ∀ i, Balance W 10 M (s.count i) (s.consumption i) (s.current i)
  release : Output E s.fusion
  dep : Output E s.alpha
  rad : Output E s.radiation
  sink : ∀ t ∈ Retain.I, IntegrableOn (s.sink t) E
  work : ∀ t ∈ Retain.I, IntegrableOn (s.work t) E

private theorem cut_congr {t : ℝ} (ht : t ∈ Retain.I) {f g : ℝ → ℝ}
    (eq : ∀ u ∈ Retain.I, f u = g u) :
    (∫ u in (0:ℝ)..t, f u) = ∫ u in (0:ℝ)..t, g u :=
  intervalIntegral.integral_congr (fun u hu =>
    eq u (uIcc_subset_Icc (by norm_num : (0:ℝ) ∈ Icc (0:ℝ) 10) ht hu))

theorem Data.lab (l : Data E W M s) (m : Meter D s v) (d : Regular D)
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
  let f := Burn.Operating.pair 1 1 (v.species i).neoParticles (v.species i).otherParticles
  refine ⟨f,?_,fun t _ => by simp [PulseSpeciesHistory.outwardRate,f,Burn.Operating.pair]⟩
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

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
