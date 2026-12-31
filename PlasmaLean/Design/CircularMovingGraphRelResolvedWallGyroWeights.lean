/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallGyroCost

/-! # Smooth radial weights for the inverse cube law -/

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

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {Q : Measure Book}
    {m r α M P d a L : ℝ} {p n b x : Space} {χ : Space → ℝ} {F : Space → Space}
    {z : Kinetic.State}

/-- The ratio of cyclotron frequency at a reference strength k to
dipole damping, with a smooth regularization at the origin. -/
def ratio (i : Fin 4) (α r k : ℝ) (p : Space) :=
  k * pace i p * (‖p‖ ^ 2) ^ 2 / (2 * α * H r p)

def inPhase (w : ℝ) := w / (1 + w ^ 2)

def rotation (w : ℝ) := w ^ 2 / (1 + w ^ 2)

def alongNormal (i : Fin 4) (α r k : ℝ) (p : Space) := inPhase (ratio i α r k p)

def alongCross (i : Fin 4) (α r k : ℝ) (p : Space) := rotation (ratio i α r k p)

theorem ratio_zero (i : Fin 4) (α r k : ℝ) : ratio i α r k 0 = 0 := by
  simp [ratio]

theorem ratio_nonneg (i : Fin 4) {k : ℝ} (a : 0 < α) (h : 0 < r)
    (u : 0 < k) (p : Space) : 0 ≤ ratio i α r k p := by
  have b := pace_pos i p
  have c := H_pos h p
  unfold ratio
  positivity

end WallDiffusion.Gyro
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
