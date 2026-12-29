/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteRate

/-! # The pulse target at fixed temperature and density-duration product -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Contract Set Filter Topology
open scoped NNReal ENNReal

namespace Dilute

variable {k T t : ℝ}


/-- Specify the duration and density together. Power and fuel throughput
are extensive. The wall ceilings and the output goal are unchanged. -/
def target (p : 0 < k) (s : PulseSpec) : PulseSpec where
  duration := k*s.duration
  duration_pos := mul_pos p s.duration_pos
  coreRadius := s.coreRadius
  temperatureFloor i r t := s.temperatureFloor i r (t/k)
  densityFloor i r t := ⟨(s.densityFloor i r (t/k)).val/k,
    div_pos (s.densityFloor i r (t/k)).property p⟩
  energyFloor r t := k.toNNReal^2 * s.energyFloor r (t/k)
  inventoryFloor i r t := k.toNNReal^2 * s.inventoryFloor i r (t/k)
  auxLimit t := k.toNNReal * s.auxLimit (t/k)
  fuelingLimit i t := k.toNNReal * s.fuelingLimit i (t/k)
  edgeLimit := s.edgeLimit
  wallTempLimit := s.wallTempLimit
  wallFluxLimit := s.wallFluxLimit
  initialFastEnergy := k.toNNReal^2 * s.initialFastEnergy
  goal := s.goal

theorem density_time (p : 0 < k) (s : PulseSpec) (i : PulseSpecies) (r t : ℝ) :
    ((target p s).densityFloor i r (k*t)).val * (target p s).duration =
      (s.densityFloor i r t).val * s.duration := by
  change (s.densityFloor i r (k*t/k)).val/k * (k*s.duration) = _
  rw [mul_div_cancel_left₀ _ p.ne', ← mul_assoc,div_mul_cancel₀ _ p.ne']

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
