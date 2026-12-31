/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallGyroAxes
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallGyroSoft

/-! # The algebraic split of the residual with two weighted directions -/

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

def companion (w : ℝ) (X Y : Space) :=
  (1 - rotation w) • X + inPhase w • Y

theorem companion_eq (w : ℝ) (X Y : Space) : w • companion w X Y = combine w X Y := by
  rw [companion, smul_add, smul_smul, smul_smul, ← normal_id, ← cross_id]
  rfl

theorem Frame.companion_bound (h : Frame k b n A₁ A₂) (w : ℝ) :
    ‖companion w A₁ A₂‖ ≤ ‖n‖ / ‖b‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  refine (h.squared _ _).trans (mul_le_of_le_one_left (sq_nonneg _) ?_)
  linarith only [phase_id w, (rotation_range w).1]

theorem Frame.turn (h : Frame k b n A₁ A₂) : cross b A₁ = k • A₂ := by
  rw [h.normal, h.tangent, ← crossBilinear_apply, map_smul, crossBilinear_apply,
    smul_smul, div_eq_mul_inv]

theorem Frame.split (h : Frame k b n A₁ A₂) (w d : ℝ) :
    n + cross b (combine w A₁ A₂) - d • combine w A₁ A₂ =
      (1 - rotation w) • (n - k • A₁) + rotation w • (n + cross b A₂) +
      (k - d * w) • companion w A₁ A₂ := by
  have m : (d * w) • companion w A₁ A₂ = d • combine w A₁ A₂ := by
    rw [← smul_smul, companion_eq]
  rw [sub_smul k (d * w), m]
  simp only [combine, companion, ← crossBilinear_apply, map_add, map_smul]
  simp only [crossBilinear_apply, h.turn]
  module

end WallDiffusion.Gyro
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
