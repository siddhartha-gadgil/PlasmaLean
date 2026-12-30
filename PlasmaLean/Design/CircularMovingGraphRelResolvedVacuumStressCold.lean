/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVacuumStressRow

/-! # Quantitative gap between the two isotropic velocity coefficients in the cold limit -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Resolved.Onset
open Flight.Species Kernel Angular
open Velocity

namespace ShapeBound
variable {a : Preparation} {c : ℝ} (x : Zone a c 1)

theorem separation {d t e mD mT mE : ℝ}
    (hd : 0 < d) (ht : 0 < t) (g : e < 18.2) (h : 32 ≤ d+t+e)
    (u : 0 < mT) (v : mE ∈ Ioo (510:ℝ) 511) (r : 1875000 < mD) :
    0.00083 * (d+t+e) < (d+t)/mE + t/mT - (t+e)/mD := by
  have p := div_nonneg ht.le u.le
  have j : (d+t)/511 ≤ (d+t)/mE :=
    div_le_div_of_nonneg_left (add_pos hd ht).le (by linarith [v.1]) v.2.le
  have k : (t+e)/mD ≤ (d+t+e)/1875000 := by
    apply le_trans (div_le_div_of_nonneg_right (show t+e ≤ d+t+e by linarith) (by linarith : 0 ≤ mD))
    exact div_le_div_of_nonneg_left (by linarith) (by norm_num) r.le
  linarith only [p,j,k,g,h]

theorem cold_margin (s : a.Sharp) :
    0.00083 < Velocity.Z (calibrated x) 0 - ZB (calibrated x) 0 := by
  let b := calibrated x
  apply lt_of_mul_lt_mul_right _ (b.moments 0).total_pos.le
  rw [cold_gap,b.cold_total,add_div]
  apply separation
    (half_pos (div_pos b.D.A_pos b.D.mass_pos))
    (half_pos (div_pos b.T.A_pos b.T.mass_pos))
    (electron_cold x s) _ b.T.mass_pos ⟨mass_bounds.1,mass_bounds.2.1⟩
      mass_bounds.2.2.1
  rw [← add_div]
  exact total_cold x

end ShapeBound

end Resolved.Onset
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
