/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnBoschNominal
public import PlasmaLean.Theory.Contract.FinitePulse

/-! # Finite-pulse specification for a homogeneous core and pressure shell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Burn.Operating

open MeasureTheory Set Bath.Burn PlasmaLean.Contract
open scoped NNReal

/-- Radius is the enclosed volume fraction. The two cells have initial electron
densities 10²⁰ and 9·10¹⁹ per cubic metre. -/
structure Geometry where
  V : ℝ
  θ : ℝ
  pos : 0 < V
  inner : 0 < θ
  outer : θ < 1

namespace Geometry
variable (g : Geometry)

def core (r : ℝ) := 10^20 * g.V * min r g.θ
def shell (r : ℝ) := 9*10^19 * g.V * max (r-g.θ) 0
def count (r : ℝ) := g.core r + g.shell r

theorem weights {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) :
    g.core r ∈ Icc 0 (g.core 1) ∧ g.shell r ∈ Icc 0 (g.shell 1) := by
  have p := g.pos
  unfold core shell
  exact ⟨⟨mul_nonneg (by positivity) (le_min hr.1.le g.inner.le),
    mul_le_mul_of_nonneg_left (min_le_min hr.2 le_rfl) (by positivity)⟩,
    ⟨mul_nonneg (by positivity) (le_max_right _ _),
    mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub hr.2 le_rfl) le_rfl) (by positivity)⟩⟩

theorem count_pos : 0 < g.count 1 := by
  have p := g.pos
  unfold count core
  exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) (lt_min one_pos g.inner))
    (g.weights (right_mem_Ioc.mpr one_pos)).2.1

end Geometry

def charge (i : PulseSpecies) : ℝ := match i with
  | .electron => 0.86
  | _ => 0.43

def floorDensity (i : PulseSpecies) : Ioi (0:ℝ) := match i with
  | .electron => ⟨76*10^18, by norm_num⟩
  | _ => ⟨38*10^18, by norm_num⟩

/-- Predeclared ten-second operating point. The wall envelopes are requirements
on an independent material model. The gain convention concerns absorbed energy. -/
def spec (g : Geometry) : PulseSpec where
  duration := 10
  duration_pos := by norm_num
  coreRadius := ⟨g.θ/2, by constructor <;> linarith [g.inner,g.outer]⟩
  temperatureFloor := fun _ _ _ => ⟨10, by norm_num⟩
  densityFloor := fun i _ _ => floorDensity i
  energyFloor := fun r _ => (38 * Fusion.keV * g.count r).toNNReal
  inventoryFloor := fun i r _ => (charge i * g.count r).toNNReal
  auxLimit := fun _ => (0.51 * Fusion.keV * g.count 1).toNNReal
  fuelingLimit := fun _ _ => 0
  edgeLimit := fun _ => 22
  wallTempLimit := 1000
  wallFluxLimit := 10000000
  initialFastEnergy := 0
  goal := .absorbedGain 13 (by norm_num)

/-- Wall histories and cycle draw supplied by the plant model. -/
structure Plant where
  temp : ℝ → ℝ
  flux : ℝ → ℝ
  drawn : ℝ≥0

def Plant.Safe (p : Plant) := ∀ t ∈ Icc (0:ℝ) 10,
  p.temp t ∈ Icc 0 1000 ∧ p.flux t ∈ Icc 0 10000000

abbrev I := Icc (0:ℝ) 10

/-- Single-cell data prior to adding geometric weights. -/
structure Layer where
  x : ℝ → State
  pulse : Pulse x 10
  temp : PulseSpecies → ℝ → ℝ
  tempRange : ∀ i t, t ∈ I → temp i t ∈ Icc 10 22
  radiation : ContinuousOn (fun t => (x t).B) I
  other : ContinuousOn (fun t => (x t).L + (x t).C + (x t).Z) I
  burn : 0.04091 < (x 10).b

namespace Layer
variable (a : Layer)

def aux : PulseRate 10 := ⟨fun t => (a.x t).H,
  ContinuousOn.intervalIntegrable_of_Icc (by norm_num) fun t ht =>
    (((a.pulse.rates t ht).exhaust (a.pulse.bounds t ht)).1.continuousAt.div_const 2).continuousWithinAt⟩

def dep : PulseRate 10 := ⟨fun t => (a.x t).D + 22.5*(a.x t).J, by
  apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
  have f : ContinuousOn (fun t => (a.x t).fast) I :=
    fun t ht => (a.pulse.rates t ht).fast.continuousAt.continuousWithinAt
  have w : ContinuousOn (fun t => (a.x t).WF) I :=
    fun t ht => (a.pulse.rates t ht).stock.continuousAt.continuousWithinAt
  unfold State.D State.J
  fun_prop⟩

def rad : PulseRate 10 := ⟨_,a.radiation.intervalIntegrable_of_Icc (by norm_num)⟩
def remLoss : PulseRate 10 := ⟨_,a.other.intervalIntegrable_of_Icc (by norm_num)⟩
def release : PulseRate 10 := ⟨fun t => 17589*(a.x t).R,a.pulse.burn.const_mul _⟩
def exhaust : PulseRate 10 := ⟨fun t => -2*(a.x t).ash, by
  apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
  exact fun t ht => ((a.pulse.rates t ht).ash.continuousAt.const_mul _).continuousWithinAt⟩

theorem subpulse {t : ℝ} (ht : t ∈ I) : Pulse a.x t :=
  ⟨ht,a.pulse.initial,fun r hr => a.pulse.rates r (Icc_subset_Icc_right ht.2 hr),
    fun r hr => a.pulse.bounds r (Icc_subset_Icc_right ht.2 hr),
    (PulseRate.mk _ a.pulse.burn).intervalIntegrable_prefix ht,
    (PulseRate.mk _ a.pulse.charge).intervalIntegrable_prefix ht⟩

theorem fusion_total {t} (ht : t ∈ I) : a.release.total t = 17589*(a.x t).b :=
  (a.subpulse ht).outputs.1

theorem ash_total {t} (ht : t ∈ I) : a.exhaust.total t = (a.x t).e - (a.x 0).e := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (a.exhaust.intervalIntegrable_prefix ht)
  intro s hs
  rw [uIcc_of_le ht.1] at hs
  have b := (a.subpulse ht).bounds s hs
  have d := (((a.subpulse ht).rates s hs).exhaust b).1
  rw [b.electron.1] at d
  exact d

theorem heat {t} (ht : t ∈ I) : (a.x t).thermal - (a.x 0).thermal =
    a.aux.total t + a.dep.total t - a.rad.total t - a.remLoss.total t := by
  have i := a.aux.intervalIntegrable_prefix ht
  have j := a.dep.intervalIntegrable_prefix ht
  have k := a.rad.intervalIntegrable_prefix ht
  have l := a.remLoss.intervalIntegrable_prefix ht
  have ij : IntervalIntegrable (fun t => a.aux.rate t + a.dep.rate t) volume 0 t := i.add j
  have ijk : IntervalIntegrable (fun t => a.aux.rate t + a.dep.rate t - a.rad.rate t)
      volume 0 t := ij.sub k
  unfold PulseRate.total
  rw [← intervalIntegral.integral_add i j, ← intervalIntegral.integral_sub ij k,
    ← intervalIntegral.integral_sub ijk l]
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (ijk.sub l)
  intro s hs
  rw [uIcc_of_le ht.1] at hs
  exact ((a.subpulse ht).rates s hs).ledger.1

theorem reserve {t} (ht : t ∈ I) : 38 ≤ (a.x t).thermal := by
  have b := a.pulse.bounds t ht
  unfold State.thermal State.WE
  linarith [b.alpha.2,b.fast.2]

end Layer

def pair (d e : ℝ) (a b : PulseRate 10) : PulseRate 10 :=
  ⟨fun t => d*a.rate t + e*b.rate t, (a.integrable.const_mul _).add (b.integrable.const_mul _)⟩

theorem pair_total (d e : ℝ) (a b : PulseRate 10) {t} (ht : t ∈ I) :
    (pair d e a b).total t = d*a.total t + e*b.total t := by
  unfold pair PulseRate.total
  dsimp only
  rw [intervalIntegral.integral_add ((a.intervalIntegrable_prefix ht).const_mul d)
    ((b.intervalIntegrable_prefix ht).const_mul e), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

end PlasmaLean.Circular.Construction.Flow.Persist.Burn.Operating
