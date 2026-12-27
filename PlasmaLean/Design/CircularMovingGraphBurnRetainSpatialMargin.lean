/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnRetainPerformance
public import PlasmaLean.Design.CircularMovingGraphBurnSpatialLedger

/-! # Spatial comparison with the retained-helium reference cells -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Retain

open MeasureTheory Set Fields Filter
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Bosch PlasmaLean.Contract
open Operating hiding Layer I species history region limits performance local_profile transport
  SpatialErrors SpatialLedger spatial_transfer spatial_family
open scoped NNReal

variable {T : ℝ} {hT : T ∈ Icc 15 15.01}

/-- The ten-second spatial contract retains the zero auxiliary budget and asks
for gain 16, leaving headroom below the homogeneous bound. -/
def spatialTarget (g : Geometry) : PulseSpec :=
  { target g with goal := .absorbedGain 16 (by norm_num) }

/-- Every positive cut has a positive design count, also inside the core. -/
theorem design_count_pos (g : Geometry) {r} (hr : r ∈ Ioc (0:ℝ) 1) : 0 < g.count r := by
  have p := g.pos
  unfold Geometry.count Geometry.core
  exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) (lt_min hr.1 g.inner))
    (g.weights hr).2.1

/-- The surviving counts exceed the required fractions of the design count. -/
theorem Layer.number_margin {q : ℝ} (l : Layer T hT q) {t} (ht : t ∈ I) (i : PulseSpecies) :
    charge i + 0.00225 < l.count i t := by
  cases i <;> norm_num [count,charge,Stock.fuel] <;> linarith [(l.cell.bounds t ht).burn]

/-- Retaining at least 86.45 percent of a fuel bounds its conditional mean energy. -/
private theorem fuel_upper {q t : ℝ} {w y : ℝ → Space → ℝ} {k : Space × Space → ℝ}
    (d : Depletion (law hT) (law hT) q 10 k w y) (f : Launch (law hT) (capped T))
    (ht : t ∈ I) (lo : 0.8645 < ∫ z, w t z ∂law hT) :
    2/3 * ((∫ z, capped T z * w t z ∂law hT) / (∫ z, w t z ∂law hT)) ≤ 18 := by
  have h : (∫ z, capped T z * w t z ∂law hT) ≤ 22.5 :=
    (integral_mono_of_nonneg (ae_of_all _ fun z =>
      mul_nonneg (f.window z).1 ((d.du t ht).2 z)) f.integrable (ae_of_all _ fun z =>
        mul_le_of_le_one_right (f.window z).1 (d.upper ht z))).trans_eq f.mean
  rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < ∫ z, w t z ∂law hT)]
  linarith

/-- Uniform reference margins for both core and edge diagnostics. -/
theorem Layer.temperature_margin {q : ℝ} (l : Layer T hT q) {t} (ht : t ∈ I)
    (i : PulseSpecies) : l.temp i t ∈ Ioo 10.3 18.2 := by
  obtain ⟨d,w,low,high⟩ := l.cell.temps t ht
  have p : 0.8645 < 2*(l.x t).fuel := by
    unfold Stock.fuel
    linarith [(l.cell.bounds t ht).burn]
  obtain ⟨x,y⟩ := l.cell.counts t ht
  cases i
  · unfold temp
    constructor <;> linarith [fuel_upper l.cell.depletion l.cell.launch ht (p.trans_eq x.symm)]
  · unfold temp
    constructor <;>
      linarith [fuel_upper l.cell.depletion.flip l.cell.launch ht (p.trans_eq y.symm)]
  · exact ⟨low,high⟩


/-- The observations used by the spatial comparison. The temperature and
thermal inventory are physical velocity measurements. The output here
is event-calibrated energy per initial electron, in keV. -/
structure Reference where
  count : PulseSpecies → ℝ → ℝ
  temp : PulseSpecies → ℝ → ℝ
  thermal : ℝ → ℝ
  release : PulseRate 10
  dep : PulseRate 10
  number_margin : ∀ {t}, t ∈ I → ∀ i, charge i + 0.00225 < count i t
  number_le : ∀ {t}, t ∈ I → ∀ i, count i t ≤ 1
  temperature_margin : ∀ {t}, t ∈ I → ∀ i, temp i t ∈ Ioo 10.3 18.2
  storage : ∀ {t}, t ∈ I → 38.95 < thermal t
  available : ∀ {t}, t ∈ I → 0.00074*t ≤ 3500/17589*release.total t-dep.total t
  output : 817 ≤ release.total 10

/-- Extraction for the original retained-helium trajectory at either density. -/
def Layer.reference {q : ℝ} (l : Layer T hT q) : Reference where
  count := l.count
  temp := l.temp
  thermal := fun t => (l.x t).thermal
  release := l.release
  dep := l.dep
  number_margin := fun ht => l.number_margin ht
  number_le := by
    intro t ht i
    have a := (l.cell.bounds t ht).ash
    unfold Stock.ash at a
    cases i <;> norm_num [Layer.count,Stock.fuel] <;>
      linarith only [a,(l.cell.bounds t ht).fast.1]
  temperature_margin := fun ht => l.temperature_margin ht
  storage := fun ht => (l.cell.bounds _ ht).storage
  available := by
    intro t ht
    have m : 0.00074*t ≤ 3500*(l.x t).b-l.dep.total t := l.cell.available t ht
    rw [l.fusion_total ht]
    linarith only [m]
  output := by
    rw [l.fusion_total (by constructor <;> norm_num)]
    linarith only [l.cell.gain]

instance {q : ℝ} : CoeOut (Layer T hT q) Reference := ⟨Layer.reference⟩

namespace Reference

variable (g : Geometry) (a b : Reference)

def heat (r t : ℝ) :=
  Fusion.keV*g.core r*a.thermal t + Fusion.keV*g.shell r*b.thermal t

def particles (r : ℝ) (i : PulseSpecies) (t : ℝ) := g.core r*a.count i t + g.shell r*b.count i t

def density (r : ℝ) (i : PulseSpecies) (t : ℝ) :=
  if r ≤ g.θ then 10^20*a.count i t else 9*10^19*b.count i t

def temperature (r : ℝ) (i : PulseSpecies) :=
  if r ≤ g.θ then a.temp i else b.temp i

end Reference

variable {a b : Reference} {g : Geometry} {h : PulseHistory 10} {ρ : ℝ}

/-- All cut errors are relative to the full design, including any omitted collar.
The two power errors compare to the occupied cells at radius ρ. Multiplication by
elapsed time on integration preserves the alpha reserve on arbitrarily short prefixes.
Quantities are in joules, watts, keV and particles per cubic metre. -/
structure SpatialErrors (g : Geometry) (a b : Reference)
    (ρ : ℝ) (h : PulseHistory 10) : Prop where
  occupied : ρ ∈ Ioc g.θ 1
  heat : ∀ r ∈ Ioc (0:ℝ) 1, ∀ t ∈ I, Reference.heat g a b r t -
    0.9*Fusion.keV*g.count r ≤ (h.volume r).energy t
  particles : ∀ r ∈ Ioc (0:ℝ) 1, ∀ t ∈ I, ∀ i, Reference.particles g a b r i t -
    0.002*g.count r ≤ ((h.volume r).species i).inventory t
  density : ∀ r ∈ Icc (0:ℝ) (g.θ/2), ∀ t ∈ I, ∀ i, Reference.density g a b r i t -
    5*10^18 ≤ ((h.volume r).species i).density t
  core : ∀ r ∈ Icc (0:ℝ) (g.θ/2), ∀ t ∈ I, ∀ i, Reference.temperature g a b r i t -
    0.25 ≤ ((h.volume r).species i).temperature t
  edge : ∀ t ∈ I, ∀ i, ((h.volume 1).species i).temperature t ≤
    Reference.temperature g a b 1 i t + 3.5
  birth : ∀ t ∈ I, (power g ρ a.release b.release).rate t -
    0.002*Fusion.keV*g.count ρ ≤ h.fusion.rate t
  dep : ∀ t ∈ I, (h.volume 1).alphaDep.rate t ≤ (power g ρ a.dep b.dep).rate t +
    0.0003*Fusion.keV*g.count ρ

/-- The occupied layers determine a valid positive cut. -/
theorem SpatialErrors.cut (e : SpatialErrors g a b ρ h) : ρ ∈ Ioc (0:ℝ) 1 :=
  ⟨g.inner.trans e.occupied.1,e.occupied.2⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Retain
