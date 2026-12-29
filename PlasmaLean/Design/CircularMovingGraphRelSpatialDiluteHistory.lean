/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteRate

/-! # Dilated species, heat and wall accounts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Contract Set Filter Topology
open scoped NNReal ENNReal

namespace Dilute

variable {k T t : ℝ}


def species (k : ℝ) (f : PulseSpeciesHistory T) : PulseSpeciesHistory (k*T) where
  density t := f.density (t/k) / k
  temperature t := f.temperature (t/k)
  inventory t := k^2 * f.inventory (t/k)
  fueling := clock k f.fueling
  otherSource := clock k f.otherSource
  neoParticles := clock k f.neoParticles
  otherParticles := clock k f.otherParticles
  neoHeat := clock k f.neoHeat
  turbulentHeat := clock k f.turbulentHeat

def account (k : ℝ) (v : PulseVolume T) : PulseVolume (k*T) where
  species i := species k (v.species i)
  energy t := k^2 * v.energy (t/k)
  fusion := clock k v.fusion
  aux := clock k v.aux
  alphaDep := clock k v.alphaDep
  radiation := clock k v.radiation
  otherLoss := clock k v.otherLoss

/-- The wall heat flux divides the total power by physical area. Cycle
accounts are rescaled together, without assuming an electrical plant. -/
def history (k : ℝ) (h : PulseHistory T) : PulseHistory (k*T) where
  volume r := account k (h.volume r)
  radialElectricField r t := h.radialElectricField r (t/k) / k
  startupAbsorbed := (k.toNNReal)^2 * h.startupAbsorbed
  grossCycleElectric := (k.toNNReal)^2 * h.grossCycleElectric
  drawnCycleElectric := (k.toNNReal)^2 * h.drawnCycleElectric
  wallTemperature t := h.wallTemperature (t/k)
  wallHeatFlux t := h.wallHeatFlux (t/k)/k

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
