/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnContract

/-! # Operating history for a homogeneous core and pressure shell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Burn.Operating

open MeasureTheory Set Bath.Burn PlasmaLean.Contract
open scoped NNReal

def number (i : PulseSpecies) (s : State) := match i with
  | .electron => s.e
  | _ => s.fuel

variable (g : Geometry) (p : Plant) (a b : Layer)

/-- The plasma-side trace at the vessel interface uses the shell temperature.
The electron exhaust is a local source paired with ash removal. -/
def species (r : ℝ) (i : PulseSpecies) : PulseSpeciesHistory 10 where
  density := fun t => if r ≤ g.θ then 10^20 * number i (a.x t) else
    9*10^19 * number i (b.x t)
  temperature := if r ≤ g.θ then a.temp i else b.temp i
  inventory := fun t => g.core r * number i (a.x t) + g.shell r * number i (b.x t)
  fueling := .const 10 0
  otherSource := match i with
    | .electron => pair (g.core r) (g.shell r) a.exhaust b.exhaust
    | _ => .const 10 0
  neoParticles := .const 10 0
  otherParticles := .const 10 0
  neoHeat := .const 10 0
  turbulentHeat := .const 10 0

def power (r : ℝ) (A B : PulseRate 10) :=
  pair (Fusion.keV*g.core r) (Fusion.keV*g.shell r) A B

def region (r : ℝ) : PulseVolume 10 where
  species := species g a b r
  energy := fun t => Fusion.keV*g.core r*(a.x t).thermal + Fusion.keV*g.shell r*(b.x t).thermal
  fusion := power g r a.release b.release
  aux := power g r a.aux b.aux
  alphaDep := power g r a.dep b.dep
  radiation := power g r a.rad b.rad
  otherLoss := power g r a.remLoss b.remLoss

theorem joule : 0 < Fusion.keV := by norm_num [Fusion.keV]

/-- The electric field and transport are zero in the neutral homogeneous
comparison cells. No electrical output or prompt neutron receipt is credited. -/
def history : PulseHistory (spec g).duration where
  volume := region g a b
  radialElectricField := fun _ _ => 0
  startupAbsorbed := ⟨50*Fusion.keV*g.count 1,
    mul_nonneg (mul_nonneg (by norm_num) joule.le) g.count_pos.le⟩
  grossCycleElectric := 0
  drawnCycleElectric := p.drawn
  wallTemperature := p.temp
  wallHeatFlux := p.flux

theorem heat_balance (r : ℝ) {t} (ht : t ∈ I) :
    (region g a b r).energy t = (region g a b r).energy 0 +
    (region g a b r).remainingHeat t - (region g a b r).neoEnergy t := by
  simp only [region, PulseVolume.remainingHeat, PulseVolume.neoEnergy, PulseSpecies.sum,
    species, PulseRate.total_const, power, pair_total _ _ _ _ ht]
  linear_combination Fusion.keV*g.core r * a.heat ht + Fusion.keV*g.shell r * b.heat ht

theorem particles_balance (r : ℝ) {t} (ht : t ∈ I) (i : PulseSpecies) :
    (species g a b r i).inventory t = (species g a b r i).inventory 0 +
      (region g a b r).remainingParticles i t - (species g a b r i).neoParticles.total t := by
  have f : Fusion.fusionEnergy ≠ 0 := by unfold Fusion.fusionEnergy; exact mul_ne_zero (by norm_num) joule.ne'
  cases i <;> simp only [region, PulseVolume.remainingParticles, species, PulseRate.total_const,
    power, pair_total _ _ _ _ ht, PulseSpecies.burned, number, a.fusion_total ht,
    b.fusion_total ht, a.ash_total ht, b.ash_total ht, State.fuel, a.pulse.initial.1,
    b.pulse.initial.1] <;> field_simp <;> (try unfold Fusion.fusionEnergy) <;> ring

theorem count_bound {t} (ht : t ∈ I) (i : PulseSpecies) : charge i ≤ number i (a.x t) := by
  obtain ⟨f,e,_⟩ := (a.pulse.bounds t ht).numbers
  cases i <;> simp only [charge,number] <;> linarith

theorem transport : FinitePulseTransport (spec g) (history g p a b) := by
  refine .of_profile_floors (fun r _ _ ht => heat_balance g a b r ht)
    (fun r _ _ ht => particles_balance g a b r ht) ?_ ?_
  · intro r hr t ht
    obtain ⟨c,s⟩ := g.weights hr
    have cc := mul_nonneg joule.le c.1
    have ss := mul_nonneg joule.le s.1
    change ((38*Fusion.keV*g.count r).toNNReal : ℝ) ≤ (region g a b r).energy t
    rw [Real.coe_toNNReal (38*Fusion.keV*g.count r) (mul_nonneg (mul_nonneg (by norm_num) joule.le) (add_nonneg c.1 s.1))]
    simp only [region, Geometry.count]
    linarith only [mul_le_mul_of_nonneg_left (a.reserve ht) cc,
      mul_le_mul_of_nonneg_left (b.reserve ht) ss]
  · intro r hr t ht i
    obtain ⟨c,s⟩ := g.weights hr
    have pi : 0 ≤ charge i := by cases i <;> norm_num [charge]
    change ((charge i*g.count r).toNNReal : ℝ) ≤ (species g a b r i).inventory t
    rw [Real.coe_toNNReal (charge i*g.count r) (mul_nonneg pi (add_nonneg c.1 s.1))]
    simp only [species,Geometry.count]
    linarith only [mul_le_mul_of_nonneg_left (count_bound a ht i) c.1,
      mul_le_mul_of_nonneg_left (count_bound b ht i) s.1]

theorem power_mono {r t : ℝ} (hr : r ∈ Ioc (0:ℝ) 1)
    {A B : PulseRate 10} (ha : 0 ≤ A.rate t) (hb : 0 ≤ B.rate t) :
    (power g r A B).rate t ∈ Icc 0 ((power g 1 A B).rate t) := by
  obtain ⟨c,s⟩ := g.weights hr
  exact ⟨add_nonneg (mul_nonneg (mul_nonneg joule.le c.1) ha)
    (mul_nonneg (mul_nonneg joule.le s.1) hb),
    add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c.2 joule.le) ha)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s.2 joule.le) hb)⟩

theorem aux_bounds {t} (ht : t ∈ I) : a.aux.rate t ∈ Icc 0 0.5 := by
  have n := (a.pulse.bounds t ht).numbers
  change (a.x t).e / 2 ∈ _
  constructor <;> linarith [n.2.1,n.2.2.1]

theorem dep_pos {t} (ht : t ∈ I) : 0 ≤ a.dep.rate t := by
  have n := a.pulse.bounds t ht
  change 0 ≤ (a.x t).D + 22.5*(a.x t).J
  rw [n.deposit, State.J]
  linarith [n.fast.1]

theorem local_profile (r : ℝ) {t} (ht : t ∈ I) (i : PulseSpecies) :
    (floorDensity i).val ≤ (species g a b r i).density t ∧
      (species g a b r i).temperature t ∈ Icc 10 22 := by
  have u := count_bound a ht i
  have w := count_bound b ht i
  simp only [species]
  split
  · refine ⟨?_,a.tempRange i t ht⟩
    cases i <;> norm_num [floorDensity,charge] at * <;> linarith
  · refine ⟨?_,b.tempRange i t ht⟩
    cases i <;> norm_num [floorDensity,charge] at * <;> linarith

end PlasmaLean.Circular.Construction.Flow.Persist.Burn.Operating
