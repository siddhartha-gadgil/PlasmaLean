/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellCosineSolenoidal

/-! # The shifted test and its derivative on the light cone -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate

open Metric Real
open scoped RealInnerProductSpace
namespace Kirchhoff

open Kernel

variable {A : Space → Fiber}

def waveShift (A : Space → Fiber) (s : ℝ) (p : Ray × Space) :=
  s • A (p.2 - s • (p.1:Space))

def waveDiff (A : Space → Fiber) (s : ℝ) (p : Ray × Space) :=
  A (p.2 - s • (p.1:Space)) - s • fderiv ℝ A (p.2 - s • (p.1:Space)) (p.1:Space)

def wavePair (U : State) (F : Ray × Space → Fiber) (p : Ray × Space) :=
  inner ℂ (U p.2) (F p)

theorem wavePair_meas (U : State) {F : Ray × Space → Fiber} (h : Continuous F) :
    AEStronglyMeasurable (wavePair U F) (sphereLaw.prod volume) :=
  (continuous_inner (𝕜 := ℂ)).comp_aestronglyMeasurable
    (((Lp.stronglyMeasurable U).comp_measurable measurable_snd).aestronglyMeasurable.prodMk
      h.aestronglyMeasurable)

theorem waveShift_cont (c : ContDiff ℝ 1 A) (s : ℝ) : Continuous (waveShift A s) := by
  have h := c.continuous
  unfold waveShift
  fun_prop

theorem waveDiff_cont (c : ContDiff ℝ 1 A) (s : ℝ) : Continuous (waveDiff A s) := by
  have h := c.continuous
  have d := c.continuous_fderiv one_ne_zero
  unfold waveDiff
  fun_prop

theorem wavePair_derivative (U : State) (c : ContDiff ℝ 1 A) (s : ℝ) (p : Ray × Space) :
    HasDerivAt (fun r => wavePair U (waveShift A r) p) (wavePair U (waveDiff A s) p) s := by
  have l := ((hasDerivAt_id' s).smul_const (p.1:Space)).const_sub p.2
  have d := ((c.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s l)
  have b := (hasDerivAt_const s (U p.2)).inner ℂ ((hasDerivAt_id' s).smul d)
  simp only [Function.comp_def,one_smul,
    map_neg,smul_neg,neg_add_eq_sub,inner_zero_left,add_zero] at b
  exact b

theorem wavePair_majorant (U : State) (c : ContDiff ℝ 1 A) (k : HasCompactSupport A)
    (t : ℝ) : ∃ b : Ray × Space → ℝ, Integrable b (sphereLaw.prod volume) ∧
      ∀ p, ∀ s ∈ ball t 1,
        ‖wavePair U (waveShift A s) p‖ ≤ b p ∧ ‖wavePair U (waveDiff A s) p‖ ≤ b p := by
  let F := fun x => ‖A x‖ + ‖fderiv ℝ A x‖
  have cp : HasCompactSupport F := k.norm.add (k.fderiv ℝ).norm
  obtain ⟨D,d⟩ := cp.exists_bound_of_continuous
    (c.continuous.norm.add (c.continuous_fderiv one_ne_zero).norm)
  obtain ⟨R,r⟩ := cp.isCompact.isBounded.subset_ball 0
  let B := ball (0:Space) (R+(|t|+1))
  have i : IsFiniteMeasure (volume.restrict B) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  have j : IntegrableOn (⇑U) B := ((Lp.memLp U).restrict B).integrable (by norm_num)
  let M := |D| + (|t|+1)*|D|
  refine ⟨fun p => ‖B.indicator (⇑U) p.2‖ * M,
    (((j.integrable_indicator measurableSet_ball).norm).comp_snd sphereLaw).mul_const _,
    fun p s hs => ?_⟩
  let y := p.2 - s • (p.1:Space)
  have a : ‖s‖ ≤ |t|+1 := by
    have v := norm_le_norm_sub_add s t
    rw [← dist_eq_norm,Real.norm_eq_abs t] at v
    linarith [mem_ball.mp hs]
  have b : ‖s • (p.1:Space)‖ ≤ |t|+1 := by
    rw [norm_smul,show ‖(p.1:Space)‖ = 1 by simp,mul_one]
    exact a
  by_cases e : p.2 ∈ B
  · have f : ‖A y‖ + ‖fderiv ℝ A y‖ ≤ |D| :=
      (le_abs_self (F y)).trans ((d y).trans (le_abs_self D))
    have g : ‖A y‖ ≤ |D| := (le_add_of_nonneg_right (norm_nonneg _)).trans f
    have l : ‖fderiv ℝ A y (p.1:Space)‖ ≤ |D| :=
      ((fderiv ℝ A y).le_opNorm _).trans (by
        rw [show ‖(p.1:Space)‖ = 1 by simp,mul_one]
        exact (le_add_of_nonneg_left (norm_nonneg _)).trans f)
    simp only [indicator_of_mem e]
    constructor
    · refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      unfold waveShift
      rw [norm_smul]
      exact (mul_le_mul a g (norm_nonneg _) (by positivity)).trans
        (le_add_of_nonneg_left (abs_nonneg _))
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((norm_sub_le ..).trans ?_) (norm_nonneg _))
    rw [norm_smul]
    exact add_le_add g (mul_le_mul a l (norm_nonneg _) (by positivity))
  have z : y ∉ tsupport F := by
    intro l
    have v := norm_le_norm_sub_add p.2 (s • (p.1:Space))
    exact e (mem_ball_zero_iff.mpr (v.trans_lt (add_lt_add_of_lt_of_le
      (mem_ball_zero_iff.mp (r l)) b)))
  have z' : ‖A y‖ + ‖fderiv ℝ A y‖ = 0 := by
    exact (show F y = 0 from image_eq_zero_of_notMem_tsupport z)
  have za : A y = 0 := norm_le_zero_iff.mp (by linarith [norm_nonneg (fderiv ℝ A y)])
  have zd : fderiv ℝ A y = 0 := norm_le_zero_iff.mp (by linarith [norm_nonneg (A y)])
  unfold y at za zd
  simp [waveShift,waveDiff,wavePair,indicator_of_notMem e,za,zd]

end Kirchhoff
end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
