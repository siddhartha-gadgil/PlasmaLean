/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteMeter

/-! # Recompute the velocity center on each enlarged cell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Contract Set Filter Topology
open scoped NNReal ENNReal

open Fields Cuts Cuts.PhaseMoment
open scoped ContDiff RealInnerProductSpace

namespace Dilute


open Cuts.Cube
variable {k : ℝ} {D : Set Space}

def cell (k : ℝ) (c : Cube.Cell) : Cube.Cell :=
  ⟨region k c.F,channel k k⁻¹ c.ρ,channel k k⁻¹ c.J⟩

theorem cell_mean (p : 0 < k) (c : Cube.Cell) (m : MeasurableSet c.F) (t : ℝ) :
    (cell k c).mean t = c.mean (t/k) := by
  simp only [Cube.Cell.mean,cell,amount p m,vector,integrate p m]
  rw [show k⁻¹ * k^3 = k^2 by field_simp,mul_inv,smul_smul]
  rw [mul_right_comm,inv_mul_cancel₀ (by positivity : k^2 ≠ 0),one_mul]

theorem centered_at (p : 0 < k) (c : Cube.Cell) (m : MeasurableSet c.F)
    (v : ℝ → Space → ℝ) (t : ℝ) (x : Space) :
    centeredMoment (cell k c) (channel k k⁻¹ v) t x =
      channel k k⁻¹ (centeredMoment c v) t x := by
  rw [centeredMoment,cell_mean p c m]
  simp only [centeredMoment,cell,channel,smul_eq_mul,real_inner_smul_right]
  ring

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
