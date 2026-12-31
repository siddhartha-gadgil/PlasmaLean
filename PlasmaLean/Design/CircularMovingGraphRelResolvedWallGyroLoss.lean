/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallGyroVariable
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallGyroRadialDerivative

/-! # Radial weights on the full momentum range -/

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

variable {f g : Space → ℝ} {X Y : Space → Space} {k s w : ℝ}
open Bath.Burn.Retain

variable {G A : Set Book} {u : Jet Kinetic.State} {C B t : ℝ}
variable {A₁ A₂ : Space}

theorem alongNormal_radial (i : Fin 4) (a : 0 < α) (h : 0 < r) (k : ℝ) :
    Radial (alongNormal i α r k) :=
  ⟨alongNormal_smooth i a h k, alongNormal_invariant i α r k⟩

theorem alongCross_radial (i : Fin 4) (a : 0 < α) (h : 0 < r) (k : ℝ) :
    Radial (alongCross i α r k) :=
  ⟨alongCross_smooth i a h k, alongCross_invariant i α r k⟩

theorem rotation_range (w : ℝ) : rotation w ∈ Icc (0 : ℝ) 1 := by
  have e : 0 < 1 + w ^ 2 := by positivity
  exact ⟨div_nonneg (sq_nonneg _) e.le, (div_le_one e).mpr (by linarith)⟩

theorem phase_id (w : ℝ) : inPhase w ^ 2 + rotation w ^ 2 = rotation w := by
  unfold inPhase rotation
  have j : 0 < 1 + w ^ 2 := by positivity
  field_simp

theorem cross_id (w : ℝ) : rotation w = w * inPhase w := by
  rw [rotation, inPhase]
  ring

theorem normal_id (w : ℝ) : inPhase w = w * (1 - rotation w) := by
  unfold inPhase rotation
  have j : 0 < 1 + w ^ 2 := by positivity
  field_simp
  ring

end WallDiffusion.Gyro
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
