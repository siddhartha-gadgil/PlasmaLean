/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallGyroSplit

/-! # Misalignment with the field and variation of its magnitude -/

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

theorem Frame.normal_cost (h : Frame k b n A₁ A₂) :
    ‖n - k • A₁‖ = (1 - k ^ 2 / ‖b‖ ^ 2) * ‖n‖ := by
  have p := h.pos.trans_le h.lower
  have l : 0 ≤ 1 - k ^ 2 / ‖b‖ ^ 2 :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr (pow_le_pow_left₀ h.pos.le h.lower _))
  rw [h.normal, smul_smul, ← mul_div_assoc, ← sq, show n - (k ^ 2 / ‖b‖ ^ 2) • n =
      (1 - k ^ 2 / ‖b‖ ^ 2) • n by rw [sub_smul, one_smul] ]
  rw [norm_smul, Real.norm_of_nonneg l]

theorem Frame.parallel (h : Frame k b n A₁ A₂) :
    n + cross b A₂ = (⟪b, n⟫ / ‖b‖ ^ 2) • b := by
  have a := h.pos.trans_le h.lower
  rw [h.tangent, ← crossBilinear_apply, map_smul, crossBilinear_apply, double,
    smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ (pow_pos a 2).ne', one_smul,
    div_eq_inv_mul]
  abel

theorem Frame.parallel_cost (h : Frame k b n A₁ A₂) :
    ‖n + cross b A₂‖ = |⟪b, n⟫| / ‖b‖ := by
  have a := h.pos.trans_le h.lower
  rw [h.parallel, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ‖b‖)]
  field_simp

def defects (k : ℝ) (b n : Space) (w : ℝ) :=
  (1 - rotation w) * ((1 - k ^ 2 / ‖b‖ ^ 2) * ‖n‖) +
  rotation w * (|⟪b, n⟫| / ‖b‖)

theorem Frame.cost (h : Frame k b n A₁ A₂) (w d : ℝ) :
    ‖n + cross b (combine w A₁ A₂) - d • combine w A₁ A₂‖ ≤
      defects k b n w + |k - d * w| * (‖n‖ / ‖b‖) := by
  rw [h.split]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · apply (norm_add_le _ _).trans_eq
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (rotation_range w).2),
      Real.norm_of_nonneg (rotation_range w).1, h.normal_cost, h.parallel_cost]
    rfl
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h.companion_bound w) (abs_nonneg _)

end WallDiffusion.Gyro
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
