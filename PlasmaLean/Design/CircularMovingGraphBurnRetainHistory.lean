/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnRetainLayer

/-! # Paired retained-helium operating history -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Retain
open MeasureTheory Set Fields
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Bosch

open PlasmaLean.Contract
open Operating hiding Layer I species history region limits performance local_profile transport
open scoped NNReal
variable {T : ℝ} {hT : T ∈ Icc 15 15.01}
  (g : Geometry) (p : Plant) (a : Layer T hT 0.01) (b : Layer T hT 0.009)

def target (g : Geometry) : PulseSpec := { Operating.spec g with
  auxLimit := fun _ => 0
  goal := .absorbedGain 16.34 (by norm_num) }

def species (r : ℝ) (i : PulseSpecies) : PulseSpeciesHistory 10 where
  density := fun t => if r ≤ g.θ then 10^20 * a.count i t else 9*10^19*b.count i t
  temperature := if r ≤ g.θ then a.temp i else b.temp i
  inventory := fun t => g.core r*a.count i t + g.shell r*b.count i t
  fueling := .const 10 0
  otherSource := .const 10 0
  neoParticles := .const 10 0
  otherParticles := .const 10 0
  neoHeat := .const 10 0
  turbulentHeat := .const 10 0

def region (r : ℝ) : PulseVolume 10 where
  species := species g a b r
  energy := fun t => Fusion.keV*g.core r*(a.x t).thermal + Fusion.keV*g.shell r*(b.x t).thermal
  fusion := power g r a.release b.release
  aux := .const 10 0
  alphaDep := power g r a.dep b.dep
  radiation := power g r a.rad b.rad
  otherLoss := power g r a.remLoss b.remLoss

def history : PulseHistory (target g).duration where
  volume := region g a b
  radialElectricField := fun _ _ => 0
  startupAbsorbed := ⟨50*Fusion.keV*g.count 1,
    mul_nonneg (mul_nonneg (by norm_num) joule.le) g.count_pos.le⟩
  grossCycleElectric := 0
  drawnCycleElectric := p.drawn
  wallTemperature := p.temp
  wallHeatFlux := p.flux

theorem heat (r : ℝ) {t} (ht : t ∈ I) :
    (region g a b r).energy t = (region g a b r).energy 0 +
    (region g a b r).remainingHeat t - (region g a b r).neoEnergy t := by
  simp only [region, PulseVolume.remainingHeat, PulseVolume.neoEnergy, PulseSpecies.sum,
    species, PulseRate.total_const, power, pair_total _ _ _ _ ht]
  linear_combination Fusion.keV*g.core r * a.heat ht + Fusion.keV*g.shell r * b.heat ht

theorem particles (r : ℝ) {t} (ht : t ∈ I) (i : PulseSpecies) :
    (species g a b r i).inventory t = (species g a b r i).inventory 0 +
      (region g a b r).remainingParticles i t - (species g a b r i).neoParticles.total t := by
  have f : Fusion.fusionEnergy ≠ 0 := by norm_num [Fusion.fusionEnergy,Fusion.keV]
  cases i <;> simp only [region, PulseVolume.remainingParticles, species, PulseRate.total_const,
    power, pair_total _ _ _ _ ht, PulseSpecies.burned, Layer.count, a.fusion_total ht,
    b.fusion_total ht, Stock.fuel, a.cell.initial.1,b.cell.initial.1] <;>
    field_simp <;> (try unfold Fusion.fusionEnergy) <;> ring

theorem transport : FinitePulseTransport (target g) (history g p a b) := by
  refine .of_profile_floors (fun r _ _ ht => heat g a b r ht)
    (fun r _ _ ht => particles g a b r ht) ?_ ?_
  · intro r hr t ht
    obtain ⟨c,s⟩ := g.weights hr
    have cc := mul_nonneg joule.le c.1
    have ss := mul_nonneg joule.le s.1
    change ((38*Fusion.keV*g.count r).toNNReal : ℝ) ≤ (region g a b r).energy t
    rw [Real.coe_toNNReal (38*Fusion.keV*g.count r)
      (mul_nonneg (mul_nonneg (by norm_num) joule.le) (add_nonneg c.1 s.1))]
    simp only [region, Geometry.count]
    linarith only [mul_le_mul_of_nonneg_left (a.cell.bounds t ht).storage.le cc,
      mul_le_mul_of_nonneg_left (b.cell.bounds t ht).storage.le ss,cc,ss]
  · intro r hr t ht i
    obtain ⟨c,s⟩ := g.weights hr
    have pi : 0 ≤ charge i := by cases i <;> norm_num [charge]
    change ((charge i*g.count r).toNNReal : ℝ) ≤ (species g a b r i).inventory t
    rw [Real.coe_toNNReal (charge i*g.count r) (mul_nonneg pi (add_nonneg c.1 s.1))]
    simp only [species,Geometry.count]
    linarith only [mul_le_mul_of_nonneg_left (a.charge_le i ht) c.1,
      mul_le_mul_of_nonneg_left (b.charge_le i ht) s.1]

theorem local_profile (r : ℝ) {t} (ht : t ∈ I) (i : PulseSpecies) :
    (floorDensity i).val ≤ (species g a b r i).density t ∧
      (species g a b r i).temperature t ∈ Icc 10 22 := by
  have u := a.charge_le i ht
  have w := b.charge_le i ht
  simp only [species]
  split
  · refine ⟨?_,a.temp_range i ht⟩
    cases i <;> norm_num [floorDensity,charge] at * <;> linarith
  · refine ⟨?_,b.temp_range i ht⟩
    cases i <;> norm_num [floorDensity,charge] at * <;> linarith

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Retain
