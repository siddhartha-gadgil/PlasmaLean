/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallGyroWeights

/-! # Smooth invariant weights for the magnetic correction -/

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

/-- The ratio is smooth through the origin since its numerator uses
the fourth power of the momentum norm. -/
theorem ratio_smooth (i : Fin 4) (a : 0 < α) (h : 0 < r) (k : ℝ) :
    ContDiff ℝ ∞ (ratio i α r k) := by
  have c : ContDiff ℝ ∞ (Collision.H (SI.rest i)) := Capped.shell_smooth (SI.rest_pos i)
  have e : ContDiff ℝ ∞ (Collision.H r) := Capped.shell_smooth h
  have s : ContDiff ℝ ∞ (pace i) :=
    contDiff_const.mul (c.inv (fun p => (H_pos (SI.rest_pos i) p).ne'))
  exact ((contDiff_const.mul s).mul ((contDiff_norm_sq ℝ).pow 2)).div
    (contDiff_const.mul e) (fun p => (mul_pos (by positivity) (H_pos h p)).ne')

/-- Smoothness of the coefficient on the normal component. -/
theorem alongNormal_smooth (i : Fin 4) (a : 0 < α) (h : 0 < r) (k : ℝ) :
    ContDiff ℝ ∞ (alongNormal i α r k) := by
  have e := ratio_smooth i a h k
  exact e.div (contDiff_const.add (e.pow 2)) (fun _ => by positivity)

/-- Smoothness of the coefficient on the rotated component. -/
theorem alongCross_smooth (i : Fin 4) (a : 0 < α) (h : 0 < r) (k : ℝ) :
    ContDiff ℝ ∞ (alongCross i α r k) := by
  have e := ratio_smooth i a h k
  exact (e.pow 2).div (contDiff_const.add (e.pow 2)) (fun _ => by positivity)

/-- Equality on momentum spheres, including the zero sphere. -/
theorem ratio_invariant (i : Fin 4) (α r k : ℝ) (p q : Space) (e : ‖p‖ ^ 2 = ‖q‖ ^ 2) :
    ratio i α r k p = ratio i α r k q := by
  simp only [ratio, pace, Collision.H, e]

/-- The normal coefficient is a radial test. -/
theorem alongNormal_invariant (i : Fin 4) (α r k : ℝ) (p q : Space)
    (e : ‖p‖ ^ 2 = ‖q‖ ^ 2) : alongNormal i α r k p = alongNormal i α r k q :=
  congrArg inPhase (ratio_invariant i α r k p q e)

/-- The rotated coefficient is a radial test. -/
theorem alongCross_invariant (i : Fin 4) (α r k : ℝ) (p q : Space)
    (e : ‖p‖ ^ 2 = ‖q‖ ^ 2) : alongCross i α r k p = alongCross i α r k q :=
  congrArg rotation (ratio_invariant i α r k p q e)

end WallDiffusion.Gyro
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
