/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossCharts
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTinyDevice

/-! # A smooth angular parametrization of the round observation surfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Gross
open Real

/-- The second angle runs from 0 to 2π, so the polar angle runs once
from the north pole to the south pole. -/
def spherePoint (q : Angle) :=
  cylPoint (sin (q.2/2)) q.1 (cos (q.2/2))

theorem sphere_smooth : ContDiff ℝ 2 spherePoint := by
  refine (contDiff_piLp 2).mpr fun i => ?_
  fin_cases i
  · change ContDiff ℝ 2 (fun y : Angle => sin (y.2/2) * cos y.1)
    fun_prop
  · change ContDiff ℝ 2 (fun y : Angle => sin (y.2/2) * sin y.1)
    fun_prop
  change ContDiff ℝ 2 (fun y : Angle => cos (y.2/2))
  fun_prop

theorem sphere_norm (q : Angle) : ‖spherePoint q‖ = 1 := by
  have e : ‖spherePoint q‖^2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
    change (sin (q.2/2)*cos q.1)^2 + (sin (q.2/2)*sin q.1)^2 + cos (q.2/2)^2 = 1
    linear_combination sin (q.2/2)^2 * sin_sq_add_cos_sq q.1 + sin_sq_add_cos_sq (q.2/2)
  nlinarith [norm_nonneg (spherePoint q)]

theorem longitude (z : ℂ) :
    ∃ t ∈ Icc (0:ℝ) (2*π), ‖z‖*cos t = z.re ∧ ‖z‖*sin t = z.im := by
  have m := Complex.neg_pi_lt_arg z
  have l := Complex.arg_le_pi z
  by_cases h : 0 ≤ z.arg
  · exact ⟨z.arg,⟨h,by linarith [pi_pos]⟩,Complex.norm_mul_cos_arg z,Complex.norm_mul_sin_arg z⟩
  refine ⟨z.arg + 2*π,⟨by linarith [pi_pos],by linarith⟩,?_⟩
  rw [cos_add_two_pi,sin_add_two_pi]
  exact ⟨Complex.norm_mul_cos_arg z,Complex.norm_mul_sin_arg z⟩

theorem sphere_onto {v : Space} (hv : ‖v‖ = 1) : v ∈ spherePoint '' angularCell := by
  let z : ℂ := ⟨v 0,v 1⟩
  have n : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    have h : ‖v‖^2 = 1 := by rw [hv,one_pow]
    rwa [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three] at h
  have u : v 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (v 0),sq_nonneg (v 1)]
  have p : sin (arccos (v 2)) = ‖z‖ := by
    rw [sin_arccos]
    apply (sqrt_eq_iff_mul_self_eq (by linarith) (norm_nonneg z)).mpr
    rw [← sq,Complex.sq_norm,Complex.normSq_apply]
    simp only [z]
    nlinarith
  have w := cos_arccos (show -1 ≤ v 2 by nlinarith) (by nlinarith)
  obtain ⟨t,m,h,k⟩ := longitude z
  refine ⟨(t,2*arccos (v 2)),⟨m,⟨mul_nonneg (by norm_num) (arccos_nonneg _),
    mul_le_mul_of_nonneg_left (arccos_le_pi _) (by norm_num)⟩⟩,?_⟩
  unfold spherePoint
  dsimp only
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),p,w]
  ext i
  fin_cases i
  · exact h
  · exact k
  rfl

end Gross

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
