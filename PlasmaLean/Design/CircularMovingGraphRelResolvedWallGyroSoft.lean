/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallGyroLoss

/-! # Regularization cost for inverse-cube angular diffusion -/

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

def soft (r : ℝ) (p : Space) := ‖p‖ / H r p

theorem soft_range (h : 0 < r) (p : Space) : soft r p ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (norm_nonneg _) (H_pos h p).le, (div_le_one (H_pos h p)).mpr (timelike h p).le⟩

theorem soft_loss (h : 0 < r) (p : Space) : ‖p‖ * (1 - soft r p) ≤ r := by
  have f := H_pos h p
  have j := timelike h p
  have v : H r p ≤ r + ‖p‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [H_sq]
    nlinarith [norm_nonneg p]
  have m := mul_le_mul_of_nonneg_left
    (show H r p - ‖p‖ ≤ r by linarith) (norm_nonneg p)
  unfold soft
  field_simp
  nlinarith

theorem drag_ratio (q : Rate y i α) (a : 0 < α) (h : 0 < r)
    (k : ℝ) (z : Kinetic.State) :
    drag y i z * ratio i α r k z.2.2 = k * soft r z.2.2 := by
  by_cases m : z.2.2 = 0
  · simp [m, ratio_zero, soft]
  have u := pace_pos i z.2.2
  have l := norm_pos_iff.mpr m
  have b := H_pos h z.2.2
  rw [drag, damping, frequency, q _ m, ratio, soft]
  field_simp

end WallDiffusion.Gyro
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
