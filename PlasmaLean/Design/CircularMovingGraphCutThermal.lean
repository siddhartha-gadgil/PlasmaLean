/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutGridClearance
public import PlasmaLean.Design.CircularMovingGraphBurnBoschNominal
public import PlasmaLean.Design.CircularMovingGraphCutGridThermalEnergy

/-! # A single history with measured temperatures, centered energy and all-cut performance -/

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

open Metric

/-- The first three positions are the measured species. Slow helium
contributes to thermal energy in position 3. -/
def position : PulseSpecies → Fin 4
  | .deuterium => 0
  | .tritium => 1
  | .electron => 2

/-- The moments are in SI units. Velocity in j and in the raw second
moment is scaled by the square root of half the species mass. -/
structure Thermal where
  ρ : Fin 4 → ℝ → Space → ℝ
  j : Fin 4 → ℝ → Space → Space
  raw : Fin 4 → ℝ → Space → ℝ

def Thermal.profile (f : Thermal) (t : ℝ) (i : PulseSpecies) : Moment :=
  ⟨fun z => f.ρ (position i) t z / 10^20,
   fun z => (√(2/(3*Fusion.keV)) / 10^20) • f.j (position i) t z,
   fun z => (2/(3*Fusion.keV) / 10^20) * f.raw (position i) t z⟩

def Thermal.extra (f : Thermal) (s : Signals) (t : ℝ) (z : Space) :=
  s.lab t z - ∑ i, f.raw i t z

def Thermal.correction (f : Thermal) (s : Signals) (k : Finset (Fin 3 → ℤ)) :=
  thermalGrid k f.ρ f.j (f.extra s)

def Thermal.centered (f : Thermal) (s : Signals) (k : Finset (Fin 3 → ℤ))
    (D : Set Space) (t : ℝ) :=
  ∑ i ∈ k, ∑ j : Fin 4, ∫ x in D ∩ unitCube i,
    centeredMoment ((f.correction s k).c (i,j)) (f.raw j) t x

def velocityScale (i : PulseSpecies) : ℝ :=
  √(Fusion.keV * match i with
    | .deuterium => Bosch.D
    | .tritium => Bosch.Tm
    | .electron => Bosch.electron)

variable {T : ℝ} {hT : T ∈ Icc 15 15.01} {x : Retain.Layer T hT 0.01}
  {y : Retain.Layer T hT 0.009} {bad : Set Space} {h : PulseHistory 10}
  {s : Signals} {f : Thermal} {V N D J R : ℝ} {k : Finset (Fin 3 → ℤ)}

/-- Counts, velocity moments, kinetic energy and currents must come from
the same measurements. The weak laws and reference estimates here are
hypotheses on the spatial solution. -/
structure ThermalLaws (A O W E : Set Space) (R V N : ℝ) (s : Signals) (f : Thermal) : Prop where
  pv : 0 ≤ V
  pn : 0 ≤ N
  counts : ∀ i, s.count i = f.ρ (position i)
  currents : ∀ i t z, f.j (position i) t z = velocityScale i • s.current i t z
  raw_int : ∀ j, ∀ t ∈ Retain.I, IntegrableOn (f.raw j t) E
  dispersion : Cube.Weak W (f.extra s)
  moments : ∀ j, Cube.Moments W V (f.ρ j) (f.j j)
  count_bound : ∀ j t, t ∈ Retain.I → ∀ᵐ z ∂volume.restrict W, f.ρ j t z ≤ N
  quiet : ∀ j t, t ∈ Retain.I → ∀ᵐ z ∂volume.restrict W,
    z ∉ cthickening R (frontier A) → z ∉ cthickening R (frontier O) → f.j j t z = 0

/-- Every test in the single recorded history uses the same annulus,
velocity scale, unit lattice, integrated flux convention and power data. -/
structure Passed (n : Nested A O E B U) (s : Signals) (f : Thermal) (k : Finset (Fin 3 → ℤ))
    (L : ℝ) (electric : ℝ → ℝ → ℝ) (h : PulseHistory 10) : Prop where
  recorded : Recorded U s (fun r => (f.correction s k).bulk (U r)) h
  electric_eq : h.radialElectricField = electric
  profile : ProfileReadout h U L f.profile
  ledger : SpatialLedger n.geometry (occupied O E) h
  energy : ∀ r ∈ Ioc (0:ℝ) 1, ∀ t ∈ Retain.I,
    (h.volume r).energy t = f.centered s k (U r) t
  performance : FinitePulsePerformance (spatialTarget n.geometry) h

theorem centered_energy (n : Nested A O E B U) (sub : E ⊆ W)
    (g : Grid E W k) (l : Laws A O E W J s) (q : ThermalLaws A O W E R V N s f)
    (v : (f.correction s k).Valid W V) (d : Recorded U s (fun r => (f.correction s k).bulk (U r)) h)
    {r t} (hr : r ∈ Ioc (0:ℝ) 1) (ht : t ∈ Retain.I) :
    (h.volume r).energy t = f.centered s k (U r) t := by
  have y := n.reg r (Ioc_subset_Icc_self hr)
  have b := n.sub_E (Ioc_subset_Icc_self hr)
  have a := b.trans sub
  have e := l.heat.density t ht
  have il : IntegrableOn (s.lab t) (U r) := IntegrableOn.of_bound y.bd.measure_lt_top
    e.1.aestronglyMeasurable J (e.2.filter_mono (ae_mono (Measure.restrict_mono a le_rfl)))
  rw [d.heat r hr t ht]
  exact g.centered v y b a ht (raw := f.raw) il
    (fun j => (q.raw_int j t ht).mono_set b) (ae_of_all _ (fun z => by
      simp [Thermal.extra]))

end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
