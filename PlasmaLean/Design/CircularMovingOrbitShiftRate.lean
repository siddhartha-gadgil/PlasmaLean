/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOrbitRate

/-! # Transfer of integer bounds to displaced stencils -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Frequency
open scoped fwdDiff


open Filter Topology Metric Set



open Fields MeasureTheory Real

variable {U : Set Space} (P : AmbientShift)
    (mu : MeasurableSet U) (inv : ∀ t, P.move t '' U = U)

private theorem clm_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E →L[ℝ] E} (cf : Continuous f) (a : ℕ) :
    ∃ M : ℝ, ∀ t ∈ Icc (0:ℝ) (a:ℝ), ‖f t‖ ≤ M :=
  (isCompact_Icc (a := (0:ℝ)) (b := (a:ℝ))).exists_bound_of_continuousOn
    (f := f) cf.continuousOn

include mu inv

/-- The action norm on weak gradients is controlled by the smooth metric
even when the orbit is merely continuous in the energy norm. -/
theorem pull_norm (t : ℝ) (v : gradientSpace U) :
    ‖P.pullGradient U t v‖ ≤ √‖P.metricOperator U (-t)‖ * ‖v‖ := by
  apply (testMap_dense U).induction_on
    (p := fun x => ‖P.pullGradient U t x‖ ≤ √‖P.metricOperator U (-t)‖ * ‖x‖) v
  · exact isClosed_le (P.pullGradient U t).continuous.norm (continuous_const.mul continuous_norm)
  intro u
  rw [P.pullGradient_test mu inv]
  exact P.pullTest_bound mu inv t u

theorem pull_stencil (v : gradientSpace U) (n : ℕ) (t h : ℝ) :
    Δ_[h] ^[n] (fun z => P.pullGradient U z v) t =
      P.pullGradient U t (Δ_[h] ^[n] (fun z => P.pullGradient U z v) 0) := by
  have e (r) : Δ_[h] ^[n] (fun z => P.pullGradient U z v) (r+t) =
      P.pullGradient U t (Δ_[h] ^[n] (fun z => P.pullGradient U z v) r) := by
    induction n generalizing r with
    | zero => exact P.pullGradient_add mu inv r t v
    | succ n ih =>
      simp only [Function.iterate_succ_apply',fwdDiff,add_right_comm r t h,ih,map_sub]
  simpa using e 0

/-- For the geometric shifts, the stencil shift hypothesis in
half_orbit_recurrence follows from the group law and metric bound. -/
theorem pull_shift_rate {v : gradientSpace U} (a b : ℕ)
    (r : AtOrder b (fun t => P.pullGradient U t v)) :
    StepRate b (fun j =>
      Δ_[dyStep j] ^[b] (fun t => P.pullGradient U t v) (a • dyStep j)) := by
  have c : Continuous (fun t : ℝ => P.metricOperator U (-t)) :=
    (P.metricOperator_smooth U).continuous.comp continuous_neg
  obtain ⟨M,bd⟩ := clm_bound (f := fun t => P.metricOperator U (-t)) c a
  unfold AtOrder at r
  apply r.of_le (K := √M)
  intro j
  rw [pull_stencil P mu inv]
  refine (pull_norm P mu inv _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  apply Real.sqrt_le_sqrt
  apply bd
  rw [nsmul_eq_mul]
  have p := dyStep_pos j
  exact ⟨by positivity,mul_le_of_le_one_right (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))⟩


/-- The endpoint criterion specialized to geometric pullbacks. -/
theorem pull_half_recurrence (v : gradientSpace U)
    (A : ℝ → gradientSpace U →L[ℝ] gradientSpace U)
    {n : ℕ} {K : ℝ} (inverse : ∀ x, ‖x‖ ≤ K * ‖A 0 x‖)
    (load : ∀ m ≤ n, AtOrder m (fun t => A t (P.pullGradient U t v)))
    (endLoad : HalfOrbit n (fun t => A t (P.pullGradient U t v)))
    (terms : ∀ a b : ℕ, 0 < a → a ≤ n → a+b ≤ n+1 →
      StepRate b (fun j => Δ_[dyStep j] ^[b] (fun t => P.pullGradient U t v) (a • dyStep j)) →
      StepRate (a+b) (fun j => (Δ_[dyStep j] ^[a] A 0)
        (Δ_[dyStep j] ^[b] (fun t => P.pullGradient U t v) (a • dyStep j))))
    (top : SquareSteps n (fun j =>
      (Δ_[dyStep j] ^[n+1] A 0) (P.pullGradient U ((n+1) • dyStep j) v))) :
    HalfOrbit n (fun t => P.pullGradient U t v) :=
  half_orbit_recurrence A _ inverse load endLoad (fun a b _ => pull_shift_rate P mu inv a b)
    terms top

end PlasmaLean.Circular.Construction.Flow.Persist.Frequency
