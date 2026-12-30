/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularColdElectron

/-! # The cold normal launch coefficient has a strict sign -/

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


theorem mass_separation {d t e mD mT mE : ℝ}
    (hd : 0 < d) (ht : 0 < t) (g : e < 18.2) (h : 32 ≤ d+t+e)
    (u : 0 < mT) (v : 0 < mE) (r : 3*mE < mD) :
    0 < (d+t)/mE + t/mT - (t+e)/mD := by
  apply sub_pos.mpr
  apply lt_add_of_lt_of_nonneg _ (div_nonneg ht.le u.le)
  rw [div_lt_div_iff₀ (by linarith only [r,v]) v]
  have a : t+e ≤ 3*(d+t) := by linarith
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right a v.le)
  linarith only [mul_lt_mul_of_pos_left r (add_pos hd ht)]

open Dilute.FirstFlux
variable {a : Preparation} {c N : ℝ} (z : Zone a c N)

theorem sign (h : a.Sharp) :
    ZB (calibrated z) 0 < Z (calibrated z) 0 := by
  let b := calibrated z
  apply sub_pos.mp
  apply pos_of_mul_pos_left _ (b.moments 0).total_pos.le
  rw [cold_gap]
  have j : 3*b.E.mass < b.D.mass := by
    change 3 * restEnergy Bosch.electron < restEnergy Bosch.D
    linarith only [mass_bounds.2.1,mass_bounds.2.2.1]
  apply mass_separation
    (half_pos (div_pos b.D.A_pos b.D.mass_pos))
    (half_pos (div_pos b.T.A_pos b.T.mass_pos))
    (electron_cold z h) _
    b.T.mass_pos b.E.mass_pos j
  rw [← add_div]
  exact total_cold z

end Resolved.Onset.Velocity

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
