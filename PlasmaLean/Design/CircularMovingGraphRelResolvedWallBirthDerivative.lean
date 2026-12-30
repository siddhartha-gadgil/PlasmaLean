/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallBirthKernel

/-! # Uniform derivative bounds independent of the launch set -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

namespace Matched
namespace Resolved
namespace WallBirth


open Mollifier
variable {f : Space → ℝ} {K U : Set Space} {M R r : ℝ}


theorem average_op {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Space → E}
    (m : Integrable g) (x : Space) (O : Set Space) :
    ‖∫ y in O, g (x-y)‖ ≤ ∫ y, ‖g y‖ := by
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (setIntegral_le_integral (m.comp_sub_left x).norm
    (ae_of_all _ (fun _ => norm_nonneg _))).trans_eq ?_
  exact integral_sub_left_eq_self (fun y => ‖g y‖) volume x

theorem average_first (s : ContDiff ℝ ∞ f) (h : HasCompactSupport f)
    {O : Set Space} (j : Bornology.IsBounded O) (x : Space) :
    ‖fderiv ℝ (Mollifier.average (volume.restrict O) f) x‖ ≤ ∫ y, ‖fderiv ℝ f y‖ := by
  have : IsFiniteMeasure (volume.restrict O) :=
    isFiniteMeasure_restrict.mpr j.measure_lt_top.ne
  rw [(Mollifier.derivative_average s h x).fderiv]
  exact average_op ((contDiff_infty_iff_fderiv.mp s).2.continuous.integrable_of_hasCompactSupport
    (h.fderiv ℝ)) _ _

theorem chain_eval (s : ContDiff ℝ ∞ f) (v x : Space) :
    fderiv ℝ (Edge.chain f [v]) x = (fderiv ℝ (fderiv ℝ f) x).flip v := by
  have h := (contDiff_infty_iff_fderiv.mp (contDiff_infty_iff_fderiv.mp s).2).1
  simp only [Edge.chain]
  rw [fderiv_clm_apply (h x) (differentiableAt_const _)]
  simp

theorem average_second (s : ContDiff ℝ ∞ f) (h : HasCompactSupport f)
    {O : Set Space} (j : Bornology.IsBounded O) (x : Space) :
    ‖fderiv ℝ (fderiv ℝ (Mollifier.average (volume.restrict O) f)) x‖ ≤
      ∫ y, ‖fderiv ℝ (fderiv ℝ f) y‖ := by
  have : IsFiniteMeasure (volume.restrict O) :=
    isFiniteMeasure_restrict.mpr j.measure_lt_top.ne
  have hf := (contDiff_infty_iff_fderiv.mp (contDiff_infty_iff_fderiv.mp s).2).2
  have g := hf.continuous.integrable_of_hasCompactSupport
    ((h.fderiv ℝ).fderiv ℝ) (μ:=volume)
  have b : 0 ≤ ∫ y, ‖fderiv ℝ (fderiv ℝ f) y‖ :=
    integral_nonneg (fun y => norm_nonneg (fderiv ℝ (fderiv ℝ f) y))
  apply ContinuousLinearMap.opNorm_le_bound _ b
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg b (norm_nonneg _))
  intro w
  have c := Edge.smooth_chain s [w]
  have m := Mollifier.compact_chain h [w]
  have r := average_first c m j x
  rw [← Mollifier.chain_average s h,chain_eval (Mollifier.smooth_average s h) w] at r
  refine ((ContinuousLinearMap.le_opNorm _ v).trans
    (mul_le_mul_of_nonneg_right r (norm_nonneg v))).trans ?_
  rw [mul_right_comm _ ‖v‖ ‖w‖]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [← integral_mul_const]
  apply integral_mono ((contDiff_infty_iff_fderiv.mp c).2.continuous.integrable_of_hasCompactSupport
    (m.fderiv ℝ)).norm (g.norm.mul_const _)
  intro y
  dsimp only
  rw [chain_eval s w]
  exact ((fderiv ℝ (fderiv ℝ f) y).flip.le_opNorm w).trans_eq
    (congrArg (· * ‖w‖) (ContinuousLinearMap.opNorm_flip _))

end WallBirth
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
