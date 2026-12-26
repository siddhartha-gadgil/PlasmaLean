/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Contract.FinitePulse

/-!
# Finite-pulse budget fixtures

A normalized control-volume model with nonzero outward heat and particle transport, balanced by
heating and replacement. These data test the accounting contract on a fixed positive interval.
An equilibrium and kinetic model realizing this history would be separate physical inputs.
-/
public section
noncomputable section

namespace PlasmaLean.Sanity.FinitePulse

open Set PlasmaLean.Contract

/-- Prescribed one-second operating point with radius equal to enclosed volume fraction. -/
def spec : PulseSpec where
  duration := 1
  duration_pos := by norm_num
  coreRadius := ⟨1/2, by constructor <;> norm_num⟩
  temperatureFloor := fun _ _ _ => ⟨1, zero_lt_one⟩
  densityFloor := fun _ _ _ => ⟨1, zero_lt_one⟩
  energyFloor := fun r _ => 3 * r.toNNReal
  inventoryFloor := fun _ r _ => r.toNNReal
  auxLimit := fun _ => 3
  fuelingLimit := fun _ _ => 2
  edgeLimit := fun _ => 2
  wallTempLimit := 500
  wallFluxLimit := 10
  initialFastEnergy := 0
  goal := .maintain

/-- Both fuel ions have unit outward number flux at the boundary. Two electrons balance their
charge. Each population loses one watt there, and every flow scales with the volume fraction. -/
def population (i : PulseSpecies) (r : ℝ) : PulseSpeciesHistory spec.duration where
  density := fun _ => 2
  temperature := fun _ => 2
  inventory := fun _ => 2 * r
  fueling := .const _ (match i with | .electron => 2 * r | _ => r)
  otherSource := .const _ 0
  neoParticles := .const _ (match i with | .electron => 2 * r | _ => r)
  otherParticles := .const _ 0
  neoHeat := .const _ r
  turbulentHeat := .const _ 0

/-- Six joules of thermal energy at the boundary with three watts of replacement heating. -/
def volume (r : ℝ) : PulseVolume spec.duration where
  species := fun i => population i r
  energy := fun _ => 6 * r
  fusion := .const _ 0
  aux := .const _ (3 * r)
  alphaDep := .const _ 0
  radiation := .const _ 0
  otherLoss := .const _ 0

/-- Supplied accounting history with no fusion and finite positive external heating. -/
def history : PulseHistory spec.duration where
  volume := volume
  radialElectricField := fun _ _ => 0
  startupAbsorbed := 1
  grossCycleElectric := 0
  drawnCycleElectric := 4
  wallTemperature := fun _ => 300
  wallHeatFlux := fun _ => 5

private theorem transport : FinitePulseTransport spec history := by
  constructor <;> intro r hr t ht
  · simp [history, volume, population, PulseVolume.remainingHeat, PulseVolume.neoEnergy,
      PulseSpecies.sum]
    ring
  · intro i
    cases i <;> simp [history, volume, population, PulseVolume.remainingParticles,
      PulseSpecies.burned]
  · simp [history, volume, population, PulseVolume.remainingHeat, PulseVolume.neoEnergy,
      PulseSpecies.sum, spec, Real.coe_toNNReal _ hr.1.le]
    linarith [hr.1]
  · intro i
    cases i <;> simp [history, volume, population, PulseVolume.remainingParticles,
      PulseSpecies.burned, spec, Real.coe_toNNReal _ hr.1.le] <;> linarith [hr.1]

private theorem operating : PulseOperatingLimits spec history := by
  constructor
  · intro r hr t ht i
    norm_num [spec, history, volume, population]
  · intro t ht i
    norm_num [spec, history, volume, population]
  · intro t ht
    norm_num [spec, history, volume, PulseRate.const, Set.mem_Icc]
  · intro t ht i
    cases i <;> norm_num [spec, history, volume, population, PulseRate.const, Set.mem_Icc]
  · intro t ht
    norm_num [spec, history, Set.mem_Icc]
  · intro r hr t ht
    obtain ⟨hr₀, hr₁⟩ := hr
    refine ⟨⟨?_, ?_⟩, ⟨le_rfl, le_rfl⟩, le_rfl, ⟨le_rfl, le_rfl⟩, ?_⟩
    · change 0 ≤ 3 * r
      linarith
    · change 3 * r ≤ 3 * 1
      linarith
    · intro i
      cases i <;> constructor <;> dsimp [history, volume, population, PulseRate.const] <;> linarith
  · intro t ht
    simp [history, volume, spec, PulseHistory.fusion]

/-- The operational criterion accepts steady replacement of nonzero losses. -/
theorem replenished_meets : FinitePulsePerformance spec history :=
  ⟨⟨transport, operating⟩, trivial⟩

/-- A stricter fueling allowance rejects the same history despite exact charge-flux balance. -/
theorem ambipolar_exceeds_fueling :
    (history.volume 1).AmbipolarAt 0 0 ∧
      ¬ FinitePulsePerformance { spec with fuelingLimit := fun _ _ => 1 } history := by
  constructor
  · norm_num [PulseVolume.AmbipolarAt, PulseSpeciesHistory.outwardRate, history, volume,
      population, PulseRate.const]
  · intro h
    have hf := h.maintained.2.fueling 0 ⟨le_rfl, spec.duration_pos.le⟩ .electron
    norm_num [history, volume, population, PulseRate.const, Set.mem_Icc] at hf

/-- Positive fusion yield requires energy production in addition to maintaining the plasma. -/
theorem maintained_without_yield :
    ¬ FinitePulsePerformance { spec with goal := .yield 1 zero_lt_one } history := by
  intro h
  have loss : (1 : ℝ) ≤ history.fusion.total spec.duration := h.2
  norm_num [history, volume, PulseHistory.fusion] at loss

/-- Adding equal deposited heat and losses preserves the thermal balance. With an empty initial
fast reservoir and zero fusion power, that alpha heat is unavailable even for a maintenance goal. -/
theorem unearned_alpha_heat_rejected :
    ¬ FinitePulsePerformance spec { history with volume := fun r =>
      { volume r with alphaDep := .const _ r, otherLoss := .const _ r } } := by
  intro h
  have budget := h.maintained.2.alphaAvailable 1 ⟨zero_le_one, le_rfl⟩
  norm_num [spec, volume, PulseHistory.fusion] at budget

/-- Two kinetics models differ only in the electron heat response to the radial field.
The history has zero radial field and electron heat flux one at the boundary. -/
def kinetics (electronOffset : ℝ) : PulseKinetics spec.duration where
  fieldLaw := fun _ _ _ er => er = 0
  fluxes := fun _ r _ er i => {f | f.neoHeat = r + er +
    (match i with | .electron => electronOffset | _ => 0)}

/-- The species histories pass or fail together at their common electric field. -/
theorem common_field_response_iff (offset : ℝ) :
    (kinetics offset).Matches history ↔ offset = 0 := by
  constructor
  · intro h
    have he := (h 1 ⟨zero_lt_one, le_rfl⟩ 0 ⟨le_rfl, spec.duration_pos.le⟩).2 .electron
    change (1 : ℝ) = 1 + 0 + offset at he
    linarith
  · rintro rfl r hr t ht
    refine ⟨rfl, ?_⟩
    intro i
    cases i <;> simp [kinetics, history, volume, population, PulseSpeciesHistory.fluxesAt]

end PlasmaLean.Sanity.FinitePulse
