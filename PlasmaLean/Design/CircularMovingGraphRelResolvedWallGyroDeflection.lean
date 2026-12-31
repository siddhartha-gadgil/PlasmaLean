/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallGyroProjections

/-! # Magnetic mismatch and the effect of regularizing small momentum -/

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

theorem Frame.unmatched (h : Frame k b n A₁ A₂) (y : SI.System W)
    (i : Fin 4) (z : Kinetic.State) (w : ℝ) :
    ‖residual y i z n (combine w A₁ A₂)‖ ≤
      defects k b n w + |k - drag y i z * w| * (‖n‖ / ‖b‖) +
      ‖field y i z - b‖ * (‖n‖ / ‖b‖) := by
  let V := combine w A₁ A₂
  have l : residual y i z n V =
      n + cross b V - drag y i z • V + cross (field y i z - b) V := by
    have d : cross (field y i z - b) V = cross (field y i z) V - cross b V := by
      simp only [← crossBilinear_apply, map_sub]
      rfl
    rw [residual, d]
    abel
  rw [l]
  exact (norm_add_le _ _).trans (add_le_add (h.cost w _)
    ((norm_cross_le _ _).trans (mul_le_mul_of_nonneg_left (h.bound _) (norm_nonneg _))))

theorem Frame.soft_error (f : Frame k b n A₁ A₂) (q : Rate y i α)
    (a : 0 < α) (h : 0 < r) (z : Kinetic.State) :
    ‖SI.speed i z.2.2‖ *
      (|k - drag y i z * ratio i α r k z.2.2| * (‖n‖ / ‖b‖)) ≤
        pace i z.2.2 * r * ‖n‖ := by
  have v := f.pos
  have l := v.trans_le f.lower
  have j := pace_pos i z.2.2
  have u := sub_nonneg.mpr (soft_range h z.2.2).2
  rw [drag_ratio q a h, ← mul_one_sub, abs_of_nonneg (mul_nonneg v.le u), speed_norm]
  rw [← pace]
  have d := mul_le_mul_of_nonneg_left (soft_loss h z.2.2) (show 0 ≤ k by positivity)
  have e := d.trans (mul_le_mul_of_nonneg_right f.lower h.le)
  field_simp
  nlinarith only [e, mul_le_mul_of_nonneg_right e (norm_nonneg n)]

end WallDiffusion.Gyro
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
