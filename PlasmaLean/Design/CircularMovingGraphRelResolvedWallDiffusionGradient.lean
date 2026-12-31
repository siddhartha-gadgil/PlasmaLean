/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallDiffusionProfile

/-! # Control of the spatial gradient and the streaming error -/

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
namespace WallDiffusion
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open Orbit.Magnetic
open Rel.Collision (H H_pos H_sq H_lipschitz timelike)

variable {W D : Set Space} {y : SI.System W} {i : Fin 4}
    {m r α M P : ℝ} {p q x : Space} {χ : Space → ℝ}

open InnerProductSpace

def direction (χ : Space → ℝ) (x : Space) : Space :=
  (toDual ℝ Space).symm (fderiv ℝ χ x)

theorem direction_value (χ : Space → ℝ) (x p : Space) :
    ⟪p, direction χ x⟫ = fderiv ℝ χ x p := by
  rw [real_inner_comm]
  exact toDual_symm_apply

theorem direction_norm (χ : Space → ℝ) (x : Space) :
    ‖direction χ x‖ = ‖fderiv ℝ χ x‖ :=
  (toDual ℝ Space).symm.norm_map _

theorem direction_smooth (s : ContDiff ℝ ∞ χ) : ContDiff ℝ ∞ (direction χ) :=
  (toDual ℝ Space).symm.contDiff.comp (contDiff_infty_iff_fderiv.mp s).2

theorem direction_deriv (s : ContDiff ℝ ∞ χ) (x v : Space) :
    ‖fderiv ℝ (direction χ) x v‖ ≤ ‖fderiv ℝ (fderiv ℝ χ) x‖ * ‖v‖ := by
  let A := (toDual ℝ Space).symm.toContinuousLinearEquiv
  have e : direction χ = A ∘ fderiv ℝ χ := rfl
  rw [e, fderiv_comp x A.differentiableAt
    ((contDiff_infty_iff_fderiv.mp s).2.differentiable (by simp) x), A.fderiv,
    ContinuousLinearMap.comp_apply]
  exact ((toDual ℝ Space).symm.norm_map _).trans_le
    ((fderiv ℝ (fderiv ℝ χ) x).le_opNorm v)

end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
