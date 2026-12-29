/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedMeasuredBulk

/-! # Difference of two electromagnetic momentum fluxes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open MeteredRun Column Rel.Kernel.Local.Reaction Stress
variable {r : Measurement d} {t : ℝ} {g : Radials b y L hi}


theorem flux_difference (k : ℝ) {X Y G H : Space} (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1)
    (g : ‖G‖ ≤ K) (h : ‖H‖ ≤ K) :
    ‖fieldFlux k X Y G - fieldFlux k X Y H‖ ≤ ‖k‖ * (4*K) * ‖G-H‖ := by
  have pk := (norm_nonneg _).trans g
  have u (Z : Space) (z : ‖Z‖ ≤ 1) (A : Space) : ‖⟪Z,A⟫‖ ≤ ‖A‖ :=
    (norm_inner_le_norm Z A).trans (mul_le_of_le_one_left (norm_nonneg _) z)
  have q : ‖‖G‖^2 - ‖H‖^2‖ ≤ 2*K*‖G-H‖ := by
    rw [sq_sub_sq,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖G‖+‖H‖),
      Real.norm_eq_abs,two_mul]
    exact mul_le_mul (add_le_add g h) (abs_norm_sub_norm_le _ _) (abs_nonneg _) (by positivity)
  have m : ‖⟪X,G⟫ * ⟪Y,G⟫ - ⟪X,H⟫ * ⟪Y,H⟫‖ ≤ 2*K*‖G-H‖ := by
    rw [show ⟪X,G⟫ * ⟪Y,G⟫ - ⟪X,H⟫ * ⟪Y,H⟫ =
      ⟪X,G⟫ * ⟪Y,G-H⟫ + ⟪Y,H⟫ * ⟪X,G-H⟫ by rw [inner_sub_right,inner_sub_right]; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,two_mul,add_mul]
    exact add_le_add (mul_le_mul ((u _ hx _).trans g) (u _ hy _) (norm_nonneg _) pk)
      (mul_le_mul ((u _ hy _).trans h) (u _ hx _) (norm_nonneg _) pk)
  rw [fieldFlux,fieldFlux,← mul_sub,norm_mul,mul_assoc ‖k‖]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [sub_sub_sub_comm,← sub_mul,← mul_sub]
  refine (norm_sub_le _ _).trans ?_
  have j : ‖(2:ℝ)⁻¹‖ ≤ 1 := by norm_num
  rw [norm_mul,norm_mul]
  refine (add_le_add (mul_le_mul (mul_le_mul j q (norm_nonneg _) zero_le_one)
    ((u X hx Y).trans hy) (norm_nonneg _) (by positivity)) m).trans_eq ?_
  ring

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
