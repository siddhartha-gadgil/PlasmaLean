/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

/-! # Second-order action for the reference profile with fixed mirrors -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Clipped
open Real Set MeasureTheory Filter Topology

/-- Exact second remainder after rationalizing the square root twice. -/
theorem aligned_rational {e : ℝ} (r u g : ℝ) (he : e ≠ 0) (h : 0 ≤ 1+e*r) :
    ((1+e*u)*√(g*(1+e*r)) - √g - e*(√g*(u+r/2))) / e^2 =
      √g * (u*r/(1+√(1+e*r)) - r^2/(2*(1+√(1+e*r))^2)) := by
  rw [sqrt_mul' g h]
  let s := √(1+e*r)
  have hp : 0 < 1+s := by unfold s; positivity
  have h₁ : s-1 = e*r/(1+s) := by
    rw [eq_div_iff hp.ne']
    have hh : s^2 = 1+e*r := sq_sqrt h
    nlinarith
  have h₂ : s-1-e*r/2 = -(e*r)^2/(2*(1+s)^2) := by
    calc
      _ = e*r * (1-s)/(2*(1+s)) := by rw [h₁]; field_simp; ring
      _ = _ := by rw [show 1-s = -(e*r/(1+s)) by linarith]; field_simp
  change ((1+e*u)*(√g*s) - √g - e*(√g*(u+r/2))) / e^2 =
    √g * (u*r/(1+s) - r^2/(2*(1+s)^2))
  rw [show (1+e*u)*(√g*s) - √g - e*(√g*(u+r/2)) =
    √g * ((s-1-e*r/2) + e*u*(s-1)) by ring, h₂,h₁]
  field_simp
  ring

private theorem parametric {R U : ℝ → ℝ} (θ : ℝ)
    (hr : ContinuousOn R (Icc (-π) π)) (hu : ContinuousOn U (Icc (-π) π)) :
    Continuous (fun e : ℝ => ∫ t in -π..π, √(cos t - cos θ) *
      (U t * R t/(1+√(1+e*R t)) - (R t)^2/(2*(1+√(1+e*R t))^2))) := by
  have hπ : -π ≤ π := neg_le_self pi_pos.le
  let R' := IccExtend hπ (fun t => R t)
  let U' := IccExtend hπ (fun t => U t)
  have hR : Continuous R' :=
    continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp hr)
  have hU : Continuous U' :=
    continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp hu)
  let F := fun e t : ℝ => √(cos t - cos θ) *
      (U' t * R' t/(1+√(1+e*R' t)) - (R' t)^2/(2*(1+√(1+e*R' t))^2))
  have hf : Continuous (Function.uncurry F) := by
    unfold Function.uncurry F
    fun_prop (disch := intros; positivity)
  apply (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hf (-π) π).congr
  intro e
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hπ] at ht
  simp only [F,R',U',IccExtend_of_mem _ _ ht]

/-- The quadratic coefficient of the action of the aligned reference profile.
The reference signed gap may be negative outside the mirrors. -/
theorem aligned_action {θ : ℝ} {R U : ℝ → ℝ}
    (hr : ContinuousOn R (Icc (-π) π)) (hu : ContinuousOn U (Icc (-π) π)) :
    Tendsto (fun e : ℝ => ((∫ t in -π..π, (1+e*U t)*√((cos t-cos θ)*(1+e*R t))) -
      (∫ t in -π..π, √(cos t-cos θ)) -
      e*(∫ t in -π..π, √(cos t-cos θ)*(U t+R t/2))) / e^2) (𝓝[≠] 0)
      (𝓝 (∫ t in -π..π, √(cos t-cos θ)*(U t*R t/2-(R t)^2/8))) := by
  let F := fun e t : ℝ => √(cos t - cos θ) *
      (U t * R t/(1+√(1+e*R t)) - (R t)^2/(2*(1+√(1+e*R t))^2))
  have hzero : (∫ t in -π..π, F 0 t) =
      ∫ t in -π..π, √(cos t-cos θ)*(U t*R t/2-(R t)^2/8) := by
    apply intervalIntegral.integral_congr
    intro t _
    norm_num [F]
  rw [← hzero]
  apply ((parametric θ hr hu).continuousAt (x := 0)).continuousWithinAt.tendsto.congr'
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hr
  have hsmall : ∀ᶠ e : ℝ in 𝓝 0, |e| * M < 1 :=
    (continuousAt_id.abs.mul continuousAt_const).eventually (gt_mem_nhds
      (show |(0:ℝ)| * M < 1 by simp))
  filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with e he hn
  have hπ : -π ≤ π := neg_le_self pi_pos.le
  have i₁ : IntervalIntegrable (fun t => (1+e*U t)*√((cos t-cos θ)*(1+e*R t))) volume (-π) π := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hπ]
    fun_prop
  have i₂ : IntervalIntegrable (fun t => √(cos t-cos θ)) volume (-π) π :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have i₃ : IntervalIntegrable (fun t => √(cos t-cos θ)*(U t+R t/2)) volume (-π) π := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hπ]
    fun_prop
  rw [← intervalIntegral.integral_sub i₁ i₂, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (i₁.sub i₂) (i₃.const_mul e), ← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hπ] at ht
  have hpos : 0 ≤ 1+e*R t := by
    have hl : |R t| ≤ M := by simpa using hM t ht
    have hprod : |e*R t| < 1 := by
      rw [abs_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hl (abs_nonneg e)) he
    linarith [(abs_lt.mp hprod).1]
  exact (aligned_rational _ _ _ hn hpos).symm

end PlasmaLean.Circular.Clipped
