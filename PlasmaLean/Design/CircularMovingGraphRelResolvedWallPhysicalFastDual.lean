/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularEntropy
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularVariation
public import PlasmaLean.Design.CircularMovingGraphRelJumpPairMix
public import PlasmaLean.Design.CircularMovingGraphRelJumpBalance

/-! # Absorbing a forced dipole into discrete angular dissipation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular

variable {Y : Law Species.μ} {δ κ : ℝ}

/-- Dissipation is nonnegative without an angular lower cutoff. -/
theorem loss_nonneg (Y : Law Species.μ) (p : 0 < δ) (x : Square) :
    0 ≤ Y.loss δ x := by
  rw [Law.loss,Y.dissipation]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The angular generator of a paired jump law is symmetric. -/
theorem symm (h : Y.Paired) (δ : ℝ) (x v : Square) :
    ⟪Y.generator 2 δ x,v⟫ = ⟪Y.generator 2 δ v,x⟫ := by
  change ⟪δ⁻¹ • (Y.mix 2 x - x),v⟫ = ⟪δ⁻¹ • (Y.mix 2 v - v),x⟫
  rw [real_inner_smul_left,real_inner_smul_left,inner_sub_left,inner_sub_left,
    h.symmetric,real_inner_comm x (Y.mix 2 v),real_inner_comm x v]

/-- A force with an angular inverse bounded at scale κ² costs κ in the balance. -/
theorem absorb (h : Y.Paired) (p : 0 < δ) (k : 0 < κ)
    (x v F : Square) (e : Y.generator 2 δ v = -F)
    (b : ‖v‖ ≤ κ^2 * ‖F‖) :
    2 * ⟪F,x⟫ ≤ κ * Y.loss δ x + κ * ‖F‖^2 := by
  have j := loss_nonneg Y p (κ • x - v)
  simp only [Law.loss,map_sub,map_smul,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,symm h δ x v,e,inner_neg_left] at j
  have l : ⟪F,v⟫ ≤ ‖F‖ * (κ^2 * ‖F‖) :=
    (real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))
  apply le_of_mul_le_mul_left _ k
  unfold Law.loss
  linarith only [l,j]

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
