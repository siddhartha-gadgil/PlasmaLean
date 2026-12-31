/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallGyroRadialSlope

/-! # Electric contribution to the ratio derivative -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Interval
namespace WallDiffusion.Gyro
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open Orbit Orbit.Magnetic
open Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic
open Rel.Collision (H H_pos H_sq H_lipschitz timelike)

variable {W : Set Space} {y : SI.System W} {i : Fin 4}
    {m r α k : ℝ} {p j : Space} {z : Kinetic.State}

/-- The magnetic force makes zero contribution to the radial derivative. -/
theorem momentum_force (y : SI.System W) (i : Fin 4) (z : Kinetic.State) :
    ⟪z.2.2, lorentz y i z⟫ = Collar.coupling i * ⟪z.2.2, y.E z.1 z.2.1⟫ := by
  have e := Kinetic.radial_force y i 1 z
  rw [Capped.speedField, real_inner_smul_left, real_inner_smul_left, electricForce,
    real_inner_smul_right] at e
  have p : 0 < Capped.shellEnergy 1 z.2.2 := H_pos one_pos _
  exact mul_left_cancel₀ (inv_pos.mpr p).ne' e

/-- At zero or nonzero momentum the ratio derivative is paid for by
the electric field alone. -/
theorem ratio_electric (y : SI.System W) (i : Fin 4) (a : 0 < α) (h : 0 < r)
    (u : 0 < k) (z : Kinetic.State) :
    ‖z.2.2‖ * |fderiv ℝ (ratio i α r k) z.2.2 (lorentz y i z)| ≤
      4 * ratio i α r k z.2.2 * (|Collar.coupling i| * ‖y.E z.1 z.2.1‖) := by
  have b := ratio_nonneg i a h u z.2.2
  rcases eq_or_lt_of_le (norm_nonneg z.2.2) with m | m
  · rw [← m, zero_mul]
    positivity
  obtain ⟨d, l⟩ := ratio_slope i h z.2.2
  have e := congrArg abs (ratio_rate i a h k z.2.2 (lorentz y i z))
  rw [momentum_force, abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul, abs_mul,
    abs_of_nonneg b, abs_of_nonneg (le_trans (by norm_num) d), abs_mul] at e
  apply le_of_mul_le_mul_left _ m
  rw [← mul_assoc, ← sq, e]
  have x := abs_real_inner_le_norm z.2.2 (y.E z.1 z.2.1)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left l b)
    (mul_le_mul_of_nonneg_left x (abs_nonneg _)) (by positivity) (by positivity)).trans_eq ?_
  ring

end WallDiffusion.Gyro
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
