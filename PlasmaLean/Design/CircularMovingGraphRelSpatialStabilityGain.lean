/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityScale

/-! # Removing the smoothing radius in the joint energy bound -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

namespace Stability


variable {q : Fin 6 → ℝ} {T B C J K L ε x y : ℝ}

/-- The simultaneous field and kinetic Gronwall bound increases
with the initial squared error. -/
theorem monotone (h : x ≤ y) :
    ceilingRhs q T B C J K L ε x ≤ ceilingRhs q T B C J K L ε y := by
  have le : phaseRhs q T B C J K L ε x ≤ phaseRhs q T B C J K L ε y :=
    mul_le_mul_of_nonneg_right (add_le_add h le_rfl) (Real.exp_pos _).le
  exact max_le_max le (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right le (Pulse.Discrepancy.Exterior.flow_pos q L)) le_rfl) (sq_nonneg _))

/-- The squared amplification coefficient contains neither a
dilation nor a regularization parameter. -/
def gain (q : Fin 6 → ℝ) (T C K L : ℝ) (V : Cell) :=
  max (1:ℝ) (T^2 * flowCost q L) * Real.exp ((1+K+C*T^2*flowCost q L)*T) * power V

/-- The amplification is nonnegative, including for the vacuum. -/
theorem gain_nonneg (q : Fin 6 → ℝ) (T C K L : ℝ) (V : Cell) :
    0 ≤ gain q T C K L V :=
  mul_nonneg (mul_nonneg (le_max_of_le_left zero_le_one) (Real.exp_pos _).le)
    (integral_nonneg fun _ => sq_nonneg _)

/-- The layer error disappears. Arbitrary rescalings of the starting
ball have only their ordinary volume factor. -/
theorem gain_limit (q : Fin 6 → ℝ) (T B C J K L tol : ℝ) (b : Space) (V : Cell)
    {ε : ℕ → ℝ} (lim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => ceilingRhs q T B C J K L (ε n)
      (tol^2 * (volume.real (ball b J) * power V))) atTop
      (𝓝 (gain q T C K L V * volume.real (ball b J) * tol^2)) := by
  let X := tol^2 * (volume.real (ball b J) * power V)
  have c : Continuous (fun z => ceilingRhs q T B C J K L z X) := by
    unfold ceilingRhs stateRhs phaseRhs rim
    fun_prop
  have p : 0 ≤ power V := integral_nonneg fun _ => sq_nonneg _
  have a : 0 ≤ volume.real (ball b J) := ENNReal.toReal_nonneg
  have m : ceilingRhs q T B C J K L 0 X = gain q T C K L V * volume.real (ball b J) * tol^2 := by
    unfold gain
    rw [mul_assoc _ _ (power V),mul_assoc _ _ (volume.real _),mul_assoc _ _ (tol^2)]
    rw [max_mul_of_nonneg _ _ (by positivity)]
    simp only [ceilingRhs,phaseRhs,stateRhs,rim,add_zero,mul_zero,zero_mul]
    congr 1 <;> unfold X <;> ring
  rw [← m]
  exact (c.tendsto _).comp lim

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
