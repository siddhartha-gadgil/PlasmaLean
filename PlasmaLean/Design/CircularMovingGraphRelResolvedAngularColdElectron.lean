/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularCold

/-! # Data-specific cold-edge bounds for the electron moment and total pressure -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Resolved.Onset.Velocity
open Flight.Species Kernel
variable {l : ℝ}


open Dilute.FirstFlux
variable {a : Preparation} {c N : ℝ} (z : Zone a c N)

theorem electron_cold (j : a.Sharp) :
    A (calibrated z).E.law / (calibrated z).E.mass < 18.2 := by
  have s : ∀ᵐ u ∂(calibrated z).E.law, shellK (calibrated z).E.mass u ≤ 34 := by
    change ∀ᵐ u ∂ENNReal.ofReal 1 • z.electronFlow 0, shellK (restEnergy Bosch.electron) u ≤ 34
    simpa using sharp_support z j
  refine lt_of_le_of_lt (cold_upper _ mass_bounds.1.le s) ?_
  change 544/510 * Layer.R (ENNReal.ofReal 1 • z.electronFlow 0) (restEnergy Bosch.electron) 1 < _
  have k : (0:ℝ) ∈ Icc 0 10 := by norm_num
  rw [scale_R _ _ _ zero_le_one,pressure_R,one_mul,z.electronFlow_eq k,
    (z.profile_laws k).2.moment]
  have g := initial_pressure z
  linarith only [g.2,(z.control.values k).1]

theorem total_cold :
    32 ≤ (A (calibrated z).D.law / (calibrated z).D.mass +
          A (calibrated z).T.law / (calibrated z).T.mass)/2 +
          A (calibrated z).E.law / (calibrated z).E.mass := by
  rw [← calibrated_total z]
  exact add_le_add (div_le_div_of_nonneg_right
    (add_le_add (cold_larger _) (cold_larger _)) (by norm_num)) (cold_larger _)

end Resolved.Onset.Velocity

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
