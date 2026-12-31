/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallGyroRadialSmooth

/-! # Exact derivative of the two scalar gyro weights -/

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

/-- Derivative of the normal weight as a function of the frequency ratio. -/
theorem inPhase_rate (w : ℝ) :
    HasDerivAt inPhase ((1 - w ^ 2) / (1 + w ^ 2) ^ 2) w := by
  have d := hasDerivAt_id' w
  have j := (d.pow 2).const_add 1
  convert d.fun_div j (by change 1 + w ^ 2 ≠ 0; positivity) using 1
  · rfl
  simp
  ring

/-- Derivative of the rotated weight as a function of the frequency ratio. -/
theorem rotation_rate (w : ℝ) :
    HasDerivAt rotation (2 * w / (1 + w ^ 2) ^ 2) w := by
  have d := (hasDerivAt_id' w).pow 2
  have j := d.const_add 1
  convert d.fun_div j (by change 1 + w ^ 2 ≠ 0; positivity) using 1
  · rfl
  simp
  ring

/-- Take the norm jointly, retaining the cancellation between the
derivatives of the two coefficients. -/
theorem pair_rate (i : Fin 4) (a : 0 < α) (h : 0 < r) (k : ℝ) (p j : Space) :
    (fderiv ℝ (alongNormal i α r k) p j) ^ 2 +
      (fderiv ℝ (alongCross i α r k) p j) ^ 2 =
      (fderiv ℝ (ratio i α r k) p j / (1 + ratio i α r k p ^ 2)) ^ 2 := by
  have d := ((ratio_smooth i a h k).differentiable (by simp) p).hasFDerivAt
  have f := (inPhase_rate _).comp_hasFDerivAt p d
  have g := (rotation_rate _).comp_hasFDerivAt p d
  rw [show alongNormal i α r k = inPhase ∘ ratio i α r k from rfl,
    show alongCross i α r k = rotation ∘ ratio i α r k from rfl, f.fderiv, g.fderiv]
  simp
  field_simp
  ring

end WallDiffusion.Gyro
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
