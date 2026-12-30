/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPartial

/-! # Exact highest-degree residual in the tilted heat equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt

variable {y : ℕ → ℝ → ℝ → ℝ}

theorem Chain.meridian_step (c : Chain y) (j n : ℕ) (v t z : ℝ) :
    meridian 0 (partialSum y j 0 (n+1) v t) z =
      meridian 0 (partialSum y j 0 n v t) z + v^(n+1) * meridian 0 (jet y j 0 (n+1) t) z := by
  rw [c.partial_meridian,c.partial_meridian,partial_step,partial_step,partial_step,
    jet_space y j 1,jet_space y j 0]
  unfold meridian dz
  norm_num
  ring

/-- Only the last coefficient survives the streaming recurrence. This
error carries a factor of the speed to power `n+1`. -/
theorem Chain.telescope (c : Chain y) (j n : ℕ) (v t z : ℝ) :
    (1-v*z)*partialSum y (j+1) 0 n v t z - meridian 0 (partialSum y j 0 n v t) z =
      -(v^(n+1)*z*jet y (j+1) 0 n t z) := by
  induction n with
  | zero =>
    rw [partial_zero,partial_zero,c.jet_time,c.free]
    ring
  | succ n h =>
    have d : meridian 0 (jet y j 0 (n+1) t) z =
        jet y (j+1) 0 (n+1) t z - z * jet y (j+1) 0 n t z := by
      rw [c.jet_time,c.jet_time,c.row]
      ring
    rw [partial_step,c.meridian_step,d]
    linear_combination h

theorem Chain.initial_sum (c : Chain y) (n : ℕ) (v z : ℝ) :
    partialSum y 0 0 n v 0 z = ∑ i ∈ Finset.range (n+1), (v*z)^i := by
  unfold partialSum
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_pow]
  exact congrArg (fun u => v^i * u) (c.initial i z)

theorem Chain.geometric_sum (c : Chain y) (n : ℕ) (v z : ℝ) (d : v*z ≠ 1) :
    (1-v*z)⁻¹ =
      partialSum y 0 0 n v 0 z + v^(n+1)*(jet y 0 0 (n+1) 0 z * (1-v*z)⁻¹) := by
  have e : jet y 0 0 (n+1) 0 z = z^(n+1) := c.initial _ _
  have a := sub_ne_zero.mpr d
  rw [c.initial_sum,geom_sum_eq d,e,← mul_assoc,← mul_pow]
  rw [show 1-v*z = -(v*z-1) by ring]
  field_simp
  ring

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
