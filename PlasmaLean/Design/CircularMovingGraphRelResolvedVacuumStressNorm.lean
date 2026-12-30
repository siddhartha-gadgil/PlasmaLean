/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVacuumStressBounds

/-! # Linear vanishing of both tensor rows in the occupancy fraction -/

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

namespace Resolved.Onset
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}

open Pulse Pulse.Spatial Angular LaunchStress
open Velocity

variable {b : Family J x (chargeUnit ε) M 10}
  (d : BalancedPulse b W S w Λ L F hi rate)

include d in
theorem row_norm_bound {e : Space} (h : ‖e‖ = 1) :
    let Y := J.state w Λ (S (w/Λ))
    ∃ C > (0:ℝ), ∀ z, let θ := gasFraction v w Λ z
      ‖pRow Y e z‖ ≤ C*θ ∧ ‖Velocity.stress (calibrated x) Y e z‖ ≤ C*θ := by
  intro Y
  let m := calibrated x
  obtain ⟨A,j,t⟩ := row_data_bound d h
  obtain ⟨B,u⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s:=Icc (0:ℝ) 1) (smooth_Z m).continuous.continuousOn
  obtain ⟨D,r⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s:=Icc (0:ℝ) 1) (smooth_Z₂ m).continuous.continuousOn
  have i : 0 ≤ B := (norm_nonneg _).trans (u 0 (left_mem_Icc.mpr zero_le_one))
  have k : 0 ≤ D := (norm_nonneg _).trans (r 0 (left_mem_Icc.mpr zero_le_one))
  refine ⟨2 * (1 + B + D) * A,by positivity,?_⟩
  intro z θ
  have p : 0 ≤ θ := (Mollifier.range d.width (expand Λ (outsideRegion v)) z).1
  have n := mul_nonneg j.le p
  have l : Y.scale z ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self (initial_scale d z)
  obtain ⟨a,b,c⟩ := t z
  constructor
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul,h,mul_one,Real.norm_eq_abs]
    have g := add_le_add a c
    apply le_trans g
    dsimp only [θ]
    nlinarith only [mul_nonneg (add_nonneg i k) n]
  have y : |Y.pressure z + thirdTrace (Y.stress z)| ≤ 2*(A*θ) :=
    (abs_add_le _ _).trans ((add_le_add a b).trans_eq (two_mul _).symm)
  unfold Velocity.stress Velocity.row Velocity.isotropic
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,h,mul_one,Real.norm_eq_abs]
  apply (add_le_add_left (abs_sub _ _) _).trans
  rw [abs_mul,abs_mul]
  have g := mul_le_mul y (show |Velocity.Z m _| ≤ B from u _ l) (abs_nonneg _)
    (by positivity)
  have f := mul_le_mul b (show |Z₂ m _| ≤ D from r _ l) (abs_nonneg _) n
  have j := mul_le_mul (r _ l) c (norm_nonneg _) k
  apply le_trans (add_le_add (add_le_add g f) j)
  dsimp only [θ]
  linarith only [n]

end Resolved.Onset
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
