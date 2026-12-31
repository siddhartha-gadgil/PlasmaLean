/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallGyroRadialElectric
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallGyroRadialPair

/-! # Two-weight estimate for the electric contribution -/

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

/-- Joint angular-correction bound. The estimate is uniform in the
regularization radius, scattering coefficient and reference strength. -/
theorem pair_electric (y : SI.System W) (i : Fin 4) (a : 0 < α) (h : 0 < r)
    (u : 0 < k) (z : Kinetic.State) :
    ‖z.2.2‖ ^ 2 *
      ((fderiv ℝ (alongNormal i α r k) z.2.2 (lorentz y i z)) ^ 2 +
       (fderiv ℝ (alongCross i α r k) z.2.2 (lorentz y i z)) ^ 2) ≤
      4 * (|Collar.coupling i| * ‖y.E z.1 z.2.1‖) ^ 2 := by
  let w := ratio i α r k z.2.2
  let A := |Collar.coupling i| * ‖y.E z.1 z.2.1‖
  have P : 0 ≤ A := by unfold A; positivity
  have m : 4 * w * A ≤ 2 * A * (1 + w ^ 2) := by
    linarith only [mul_nonneg P (sq_nonneg (w - 1))]
  have e := (div_le_iff₀ (show 0 < 1 + w ^ 2 by positivity)).mpr
    ((ratio_electric y i a h u z).trans m)
  have l := pow_le_pow_left₀ (by positivity) e 2
  rw [pair_rate i a h k, ← mul_pow, ← mul_div_assoc]
  simpa only [w, A, div_pow, mul_pow, sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] using l

end WallDiffusion.Gyro
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
