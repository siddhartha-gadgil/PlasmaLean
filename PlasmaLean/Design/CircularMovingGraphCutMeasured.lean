/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutCubeBound
public import PlasmaLean.Design.CircularMovingGraphCutRecord

/-! # Performance with the measured history constructed from weak moment laws -/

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
variable {A O W B E : Set Space} {c C M L : ℝ} {U : ℝ → Set Space}

variable {T : ℝ} {hT : T ∈ Icc 15 15.01} {x : Retain.Layer T hT 0.01}
  {y : Retain.Layer T hT 0.009} {bad K : Set Space} {h : PulseHistory 10}
  {ι : Type*} {u : Cube.Correction ι} {s : Signals} {V N D J : ℝ}

/-- The energy entry here is the *uncentered* quadratic velocity density.
The other entries are common physical count and source densities. -/
structure LocalData (x : Retain.Layer T hT 0.01) (y : Retain.Layer T hT 0.009)
    (D : ℝ) (A O E bad : Set Space) (s : Signals) (X : ℝ → Space → ℝ) : Prop where
  heat : ∀ t ∈ Retain.I, CellDensity A O E bad
    (Fusion.keV*(x.x t).thermal) (Fusion.keV*(y.x t).thermal) D
    (fun z => s.lab t z - X t z)
  particles : ∀ t ∈ Retain.I, ∀ i, CellDensity A O E bad (x.count i t) (y.count i t) D
    (s.count i t)
  fusion : ∀ t ∈ Retain.I, CellDensity A O E bad
    (Fusion.keV*x.release.rate t) (Fusion.keV*y.release.rate t) D (s.fusion t)
  dep : ∀ t ∈ Retain.I, CellDensity A O E bad
    (Fusion.keV*x.dep.rate t) (Fusion.keV*y.dep.rate t) D (s.alpha t)

theorem CellDensity.raise {a b : ℝ} {f : Space → ℝ}
    (h : CellDensity A O E bad a b D f) (l : D ≤ M) :
    CellDensity A O E bad a b M f :=
  ⟨h.meas,h.bound.mono (fun _ b => b.trans l),h.first.trans l,h.second.trans l,h.match_off⟩

theorem LocalData.measured (d : LocalData x y D A O E bad s u.X) (n : Nested A O E B U)
    (sub : E ⊆ W) (laws : Laws A O E W J s) (mb : MeasurableSet bad)
    (cor : u.Controlled W bad V N) (inc : D+12*N*V^2 ≤ M)
    (r : Recorded U s (fun i => u.bulk (U i)) h) :
    InventoryData x y M A O E bad U h := by
  have pn := cor.nonneg
  have l : D ≤ M := (le_add_of_nonneg_right (by positivity)).trans inc
  constructor
  · intro t ht
    refine ⟨_,cor.correct ht sub n.reg_E.op.measurableSet mb inc (d.heat t ht),?_⟩
    intro i hi
    rw [r.heat i hi t ht]
    have q := n.reg i (Ioc_subset_Icc_self hi)
    have z := (n.sub_E (Ioc_subset_Icc_self hi)).trans sub
    have e := laws.heat.density t ht
    exact (cor.thermal_integral q z ht (IntegrableOn.of_bound q.bd.measure_lt_top
      e.1.aestronglyMeasurable J (e.2.filter_mono
        (ae_mono (Measure.restrict_mono z le_rfl))))).symm
  · exact fun t ht i => ⟨_,(d.particles t ht i).raise l,fun a ha => r.particles a ha t ht i⟩
  · exact fun t ht => ⟨_,(d.fusion t ht).raise l,fun a ha => r.fusion a ha t ht⟩
  · exact fun t ht => ⟨_,(d.dep t ht).raise l,fun a ha => r.dep a ha t ht⟩

/-- A single output history realizes all the measured profiles and
fluxes and passes the pulse test. Inputs concern local weak balances,
bounded moment densities, support and the plant, with a prescribed
electric measurement. -/
theorem measured_performance (n : Nested A O E B U) (transfer : Transfers n bad M L)
    (sub : E ⊆ W) (laws : Laws A O E W J s) (timed : Timed U s)
    (cp : IsCompact K) (inside : K ⊆ E)
    (off : ∀ i, ∀ t ∈ Retain.I, ∀ᵐ x ∂volume, x ∉ K → s.current i t x = 0)
    (mb : MeasurableSet bad) (cor : u.Controlled W bad V N) (inc : D+12*N*V^2 ≤ M)
    {m : ℝ → PulseSpecies → Moment} (pro : ProfileData x y M A O E bad m)
    (d : LocalData x y D A O E bad s u.X) (electric : ℝ → ℝ → ℝ)
    {p : Plant} (safe : p.Safe) :
    ∃ h, Recorded U s (fun r => u.bulk (U r)) h ∧ h.radialElectricField = electric ∧
      ProfileReadout h U L m ∧ SpatialLedger n.geometry (occupied O E) h ∧
      FinitePulsePerformance (spatialTarget n.geometry) h := by
  obtain ⟨h,recorded,e,read,ledger⟩ := record n sub laws timed cp inside off
    (fun r => u.bulk (U r)) (fun r hr => cor.primitive (n.reg r (Ioc_subset_Icc_self hr))
      ((n.sub_E (Ioc_subset_Icc_self hr)).trans sub)) m L electric safe
  exact ⟨h,recorded,e,read,ledger,transfer pro read
    (d.measured n sub laws mb cor inc recorded) ledger⟩

end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
