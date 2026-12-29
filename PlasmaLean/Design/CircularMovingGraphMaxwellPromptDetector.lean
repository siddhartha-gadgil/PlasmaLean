/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptForced
public import PlasmaLean.Design.CircularMovingGraphMaxwellCosineScale

/-! # Translated detector slopes for compact magnetic tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open MaxwellGroup MaxwellGroup.Kirchhoff
open scoped RealInnerProductSpace ContDiff Interval

namespace Prompt

variable {A B : Space → Space}

/-- A detector resolved along a straight ray. -/
def beam (B A : Space → Space) (r : ℝ) (θ : Ray) (x : Space) :=
  ⟪B x, A (x - r • (θ:Space))⟫

def derivative (B A : Space → Space) (r : ℝ) (θ : Ray) (x : Space) :=
  ⟪B x, fderiv ℝ A (x - r • (θ:Space)) (θ:Space)⟫

def slope (B A : Space → Space) (r : ℝ) (θ : Ray) :=
  ∫ x, derivative B A r θ x

theorem beam_deriv (c : ContDiff ℝ 1 A) (r : ℝ) (θ : Ray) (x : Space) :
    HasDerivAt (fun s => beam B A s θ x) (-derivative B A r θ x) r := by
  have h := (hasDerivAt_id' r).smul_const (θ:Space)
  have a := (c.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt r (h.const_sub x)
  have b := (hasDerivAt_const r (B x)).inner ℝ a
  simpa only [Function.comp_def,beam,derivative,one_smul,map_neg,
    inner_zero_left,add_zero,inner_neg_right] using b

theorem majorant (c : ContDiff ℝ 1 A) (k : HasCompactSupport A)
    (m : MemLp B 2 volume) (t : ℝ) :
    ∃ b : Space → ℝ, Integrable b ∧ ∀ x, ∀ r ∈ ball t 1, ∀ θ,
      ‖beam B A r θ x‖ ≤ b x ∧ ‖derivative B A r θ x‖ ≤ b x := by
  let F := fun x => ‖A x‖ + ‖fderiv ℝ A x‖
  have cp : HasCompactSupport F := k.norm.add (k.fderiv ℝ).norm
  obtain ⟨D,d⟩ := cp.exists_bound_of_continuous
    (c.continuous.norm.add (c.continuous_fderiv one_ne_zero).norm)
  obtain ⟨R,h⟩ := cp.isCompact.isBounded.subset_ball 0
  let S := ball (0:Space) (R+(|t|+1))
  have i : IsFiniteMeasure (volume.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  have j : IntegrableOn B S := (m.restrict S).integrable (by norm_num)
  refine ⟨fun x => ‖S.indicator B x‖ * D,
    (j.integrable_indicator measurableSet_ball).norm.mul_const _,fun x r hr θ => ?_⟩
  let y := x - r • (θ:Space)
  have a : ‖r • (θ:Space)‖ ≤ |t|+1 := by
    rw [norm_smul,show ‖(θ:Space)‖ = 1 by simp,mul_one]
    have v := norm_le_norm_sub_add r t
    rw [← dist_eq_norm,Real.norm_eq_abs t] at v
    linarith [mem_ball.mp hr]
  by_cases e : x ∈ S
  · have w : ‖A y‖ + ‖fderiv ℝ A y‖ ≤ D := (le_abs_self (F y)).trans (d y)
    simp only [indicator_of_mem e]
    refine ⟨(norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (norm_nonneg _)).trans w) (norm_nonneg _)),
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (((fderiv ℝ A y).le_opNorm _).trans ?_) (norm_nonneg _))⟩
    rw [show ‖(θ:Space)‖ = 1 by simp,mul_one]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans w
  have z : y ∉ tsupport F := by
    intro l
    have v := norm_le_norm_sub_add x (r • (θ:Space))
    exact e (mem_ball_zero_iff.mpr (v.trans_lt (add_lt_add_of_lt_of_le
      (mem_ball_zero_iff.mp (h l)) a)))
  have z' : ‖A y‖ + ‖fderiv ℝ A y‖ = 0 :=
    (show F y = 0 from image_eq_zero_of_notMem_tsupport z)
  have za : A y = 0 := norm_le_zero_iff.mp (by linarith [norm_nonneg (fderiv ℝ A y)])
  have zd : fderiv ℝ A y = 0 := norm_le_zero_iff.mp (by linarith [norm_nonneg (A y)])
  unfold y at za zd
  simp [beam,derivative,indicator_of_notMem e,za,zd]

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
