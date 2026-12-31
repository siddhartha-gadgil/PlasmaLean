/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdCapTangent

/-! # Uniform numerical normalization of the parabolic cap majorant -/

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
open Forms
namespace Cap
variable {O : Set Space} {d n₀ : ℝ} {z₀ y₀ p n : Space} {h q₀ B t ξ : ℝ} {b : Surface O} {f : Space → ℝ} {V : Space → Space}

theorem tangent_mass :
    (∫ x in ball (0:Space) 0.88, 7 - 9*‖x‖^2) =
      Real.pi * (4*(7*0.88^3/3-9*0.88^5/5)) := by
  let g := (Iio (0.88:ℝ)).indicator (fun t => 7-9*t^2)
  have eq : (ball (0 : Space) 0.88).indicator (fun x => 7-9*‖x‖^2) =
      fun x => g ‖x‖ := by
    ext x
    simp [indicator,g,mem_ball]
  have rad : (∫ t in Ioi (0:ℝ), t^2 * g t) = 7*0.88^3/3-9*0.88^5/5 := by
    have z : (fun t => t^2 * g t) = (Iio 0.88).indicator (fun t => 7*t^2-9*t^4) := by
      ext t
      by_cases ht : t ∈ Iio (0.88:ℝ) <;> simp [g,ht]
      ring
    rw [z,setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio,
      ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by norm_num : 0 ≤ (0.88:ℝ)),
      intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      integral_pow,integral_pow]
    norm_num
  rw [← integral_indicator measurableSet_ball,eq,integral_fun_norm_addHaar volume g]
  simp only [Mollifier.dimension,Nat.reduceSub,smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,rad,
    EuclideanSpace.volume_real_ball_fin_three _ zero_le_one]
  ring

theorem factor_bound : Real.pi * Mollifier.factor ≤ 7.85 := by
  have l : IntegrableOn (fun x : Space => 7-9*‖x‖^2) (ball (0:Space) 0.88) :=
    ((show Continuous (fun x : Space => 7-9*‖x‖^2) by fun_prop).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have j : Integrable Mollifier.bump :=
    smooth_bump.continuous.integrable_of_hasCompactSupport compact_bump
  have b := (setIntegral_mono_on l ((j.const_mul (Real.exp 3)).integrableOn)
    measurableSet_ball tangent_point).trans
    (setIntegral_le_integral (j.const_mul (Real.exp 3))
      (ae_of_all _ fun _ => mul_nonneg (Real.exp_pos _).le (expNegInvGlue.nonneg _)))
  rw [tangent_mass,integral_const_mul] at b
  have e : Real.exp 3 ≤ 20.09 := by
    rw [show (3:ℝ) = (↑(3:ℕ):ℝ)*1 by norm_num, Real.exp_natCast_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 3).trans (by norm_num)
  have i : 0 < ∫ x, Mollifier.bump x := inv_pos.mp factor_pos
  rw [Mollifier.factor,← div_eq_mul_inv,div_le_iff₀ i]
  linarith only [b,mul_le_mul_of_nonneg_right e i.le,i]

end Cap

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
