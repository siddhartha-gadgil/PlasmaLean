/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdEntropy

/-! # A finite explicit normalization estimate for the three-dimensional mollifier -/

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
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

open InnerProductSpace Mollifier.Residual

/-- It suffices to retain the mass in the ball of radius 0.7. -/
theorem upper_le_exp : Mollifier.upper ≤ Real.exp 3.1 := by
  have h : ∀ x ∈ ball (0:Space) 0.7, Real.exp (-2) ≤ Mollifier.bump x := by
    intro x hx
    have l : ‖x‖ < 0.7 := mem_ball_zero_iff.mp hx
    have p : 0 < Mollifier.height 1 x :=
      (height_pos zero_lt_one).mpr (by linarith)
    unfold Mollifier.bump expNegInvGlue
    rw [ite_eq_right p.not_ge,Real.exp_le_exp]
    have r : (Mollifier.height 1 x)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ p,Mollifier.height,div_one]
      nlinarith [norm_nonneg x]
    linarith
  have j : Integrable Mollifier.bump := smooth_bump.continuous.integrable_of_hasCompactSupport compact_bump
  have b := (setIntegral_mono_on (μ:=volume)
    (integrableOn_const measure_ball_lt_top.ne) j.integrableOn measurableSet_ball h).trans
    (setIntegral_le_integral j (ae_of_all _ fun _ => expNegInvGlue.nonneg _))
  rw [setIntegral_const,smul_eq_mul,Measure.addHaar_real_ball _ _ (by norm_num : 0 ≤ (0.7:ℝ)),
    Mollifier.dimension] at b
  have l : 1 ≤ (0.7:ℝ)^3 * Real.exp 1.1 := by
    have z := Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (1.1:ℝ)) 5
    norm_num [Finset.sum_range_succ,Nat.factorial] at z
    linarith
  have i : 0 < ∫ x, Mollifier.bump x := inv_pos.mp factor_pos
  rw [Mollifier.upper,Mollifier.factor,← div_eq_mul_inv,div_le_iff₀ i]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b (Real.exp_pos 3.1).le)
  rw [show Real.exp 3.1 * (0.7^3 * volume.real (ball (0:Space) 1) * Real.exp (-2)) =
      (0.7:ℝ)^3 * Real.exp 1.1 * volume.real (ball (0:Space) 1) from by
        rw [show Real.exp 1.1 = Real.exp 3.1 * Real.exp (-2) from by
          rw [← Real.exp_add]; norm_num]
        ring]
  exact le_mul_of_one_le_left measureReal_nonneg l

theorem upper_warm : Mollifier.upper * Real.exp (-4.5) ≤ 1/4 := by
  refine (mul_le_mul_of_nonneg_right upper_le_exp (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,show (3.1:ℝ)+(-4.5) = -1.4 from by norm_num,Real.exp_neg,
    inv_eq_one_div,one_div_le_one_div (Real.exp_pos _) (by norm_num)]
  have z := Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (1.4:ℝ)) 6
  norm_num [Finset.sum_range_succ,Nat.factorial] at z
  linarith

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
