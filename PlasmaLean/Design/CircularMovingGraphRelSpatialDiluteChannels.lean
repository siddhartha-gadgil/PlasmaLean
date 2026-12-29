/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteHistory

/-! # Time-integrated heat and particle channels under dilution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Contract Set Filter Topology
open scoped NNReal ENNReal

namespace Dilute

variable {k T t : ℝ}


theorem neo (p : 0 < k) (w : PulseVolume T) (t : ℝ) :
    (account k w).neoEnergy t = k^2 * w.neoEnergy (t/k) := by
  simp only [PulseVolume.neoEnergy,PulseSpecies.sum,account,species,clock_total p,mul_add]

theorem heat (p : 0 < k) (w : PulseVolume T) (t : ℝ) :
    (account k w).remainingHeat t = k^2 * w.remainingHeat (t/k) := by
  simp only [PulseVolume.remainingHeat,PulseSpecies.sum,account,species,clock_total p,mul_add,mul_sub]

theorem particles (p : 0 < k) (w : PulseVolume T) (i : PulseSpecies) (t : ℝ) :
    (account k w).remainingParticles i t = k^2 * w.remainingParticles i (t/k) := by
  simp only [PulseVolume.remainingParticles,account,species,clock_total p,burned,mul_add,mul_sub]

theorem stock (k : ℝ) (w : PulseVolume T) (i : PulseSpecies) (t : ℝ) :
    ((account k w).species i).inventory t = k^2 * (w.species i).inventory (t/k) := rfl

theorem stored (k : ℝ) (w : PulseVolume T) (t : ℝ) :
    (account k w).energy t = k^2 * w.energy (t/k) := rfl

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
