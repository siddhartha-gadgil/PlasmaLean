/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallGyroLoss

/-! # A spatial pair adapted to a magnetic field with variable strength -/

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

/-- This is a pointwise condition. The fields need to be smooth
only for forming the stochastic test. -/
structure Frame (k : ℝ) (b n X Y : Space) : Prop where
  pos : 0 < k
  lower : k ≤ ‖b‖
  normal : X = (k / ‖b‖ ^ 2) • n
  tangent : Y = (‖b‖ ^ 2)⁻¹ • cross b n

theorem Frame.orthogonal (d : Frame k b n A₁ A₂) : ⟪A₁, A₂⟫ = 0 := by
  rw [d.normal, d.tangent, real_inner_smul_left, real_inner_smul_right, perpendicular]
  ring

theorem Frame.first (d : Frame k b n A₁ A₂) : ‖A₁‖ ≤ ‖n‖ / ‖b‖ := by
  have l := d.pos.trans_le d.lower
  rw [d.normal, norm_smul, Real.norm_of_nonneg (div_nonneg d.pos.le (sq_nonneg _))]
  field_simp
  gcongr
  exact d.lower

theorem Frame.last (d : Frame k b n A₁ A₂) : ‖A₂‖ ≤ ‖n‖ / ‖b‖ := by
  have l := d.pos.trans_le d.lower
  rw [d.tangent, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp
  exact norm_cross_le _ _

theorem Frame.squared (d : Frame k b n A₁ A₂) (u v : ℝ) :
    ‖u • A₁ + v • A₂‖ ^ 2 ≤ (u ^ 2 + v ^ 2) * (‖n‖ / ‖b‖) ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, d.orthogonal,
    norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) d.first 2)
    (sq_nonneg u), mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) d.last 2)
    (sq_nonneg v)]

def combine (w : ℝ) (X Y : Space) := inPhase w • X + rotation w • Y

theorem Frame.combined (d : Frame k b n A₁ A₂) (w : ℝ) :
    ‖combine w A₁ A₂‖ ^ 2 ≤ rotation w * (‖n‖ / ‖b‖) ^ 2 := by
  have f := d.squared (inPhase w) (rotation w)
  rwa [phase_id] at f

theorem Frame.bound (d : Frame k b n A₁ A₂) (w : ℝ) :
    ‖combine w A₁ A₂‖ ≤ ‖n‖ / ‖b‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  exact (d.combined w).trans (mul_le_of_le_one_left (sq_nonneg _) (rotation_range w).2)

end WallDiffusion.Gyro
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
