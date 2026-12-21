/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSmoothing
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Smoothing periodic plane-valued functions

Translation places all dependence on the evaluation point in the kernel.
Differentiating there leaves the continuous input untouched.
-/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.CircleEquation
open Set Real MeasureTheory Filter
open scoped Topology Interval

private theorem translated_deriv {f : ℝ → Plane} (cf : Continuous f)
    {k : ℝ → ℝ} (dk : Differentiable ℝ k) (ck : Continuous (deriv k)) (x : ℝ) :
    HasDerivAt (fun z => ∫ t in (0:ℝ)..2*π, k (t-z) • f t)
      (∫ t in (0:ℝ)..2*π, -deriv k (t-x) • f t) x := by
  let F := fun z t => k (t-z) • f t
  let G := fun z t => -deriv k (t-z) • f t
  have cF (z : ℝ) : Continuous (F z) := (dk.continuous.comp
    (continuous_id.sub continuous_const)).smul cf
  have cG : Continuous (Function.uncurry G) := by unfold Function.uncurry G; fun_prop
  have cg : Continuous (G x) := cG.comp ((continuous_const (y := x)).prodMk continuous_id)
  have compact := (isCompact_closedBall x 1).prod (isCompact_uIcc (a := 0) (b := 2*π))
  obtain ⟨M,hM⟩ := compact.exists_bound_of_continuousOn cG.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (bound := fun _ => M)
    (Metric.closedBall_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun z => (cF z).aestronglyMeasurable)
    ((cF x).intervalIntegrable ..) cg.aestronglyMeasurable
    (Eventually.of_forall fun t ht z hz => hM (z,t) ⟨hz,uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const ?_).2
  filter_upwards with t _ z _
  have h : HasDerivAt (fun y => k (t-y)) (-deriv k (t-z)) z := by
    simpa [Function.comp_def] using
      (dk (t-z)).hasDerivAt.comp z ((hasDerivAt_id' z).const_sub t)
  exact h.smul_const (f t)

private theorem translated_smooth {f : ℝ → Plane} (cf : Continuous f) {k : ℝ → ℝ}
    (n : ℕ) (ck : ContDiff ℝ n k) :
    ContDiff ℝ n (fun x => ∫ t in (0:ℝ)..2*π, k (t-x) • f t) := by
  induction n generalizing k with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x t => k (t-x) • f t)
      ((ck.continuous.comp (continuous_snd.sub continuous_fst)).smul (cf.comp continuous_snd)) _ _
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv] at ck ⊢
    have hd := translated_deriv cf ck.1 ck.2.2.continuous
    refine ⟨fun x => (hd x).differentiableAt,?_,?_⟩
    · simp
    · rw [funext (fun x => (hd x).deriv)]
      exact ih ck.2.2.neg

/-- A periodic kernel transfers its full finite regularity to the average
of a continuous periodic correction. -/
theorem Kernel.smooth {S : Kernel} {f : ℝ → Plane} (cf : Continuous f)
    (pf : Function.Periodic f (2*π)) (pk : Function.Periodic S.k (2*π)) (n : ℕ)
    (cs : ContDiff ℝ n S.k) : ContDiff ℝ n (S.apply f) := by
  have eq : S.apply f = fun x => ∫ t in (0:ℝ)..2*π, S.k (t-x) • f t := by
    funext x
    let F := fun t => S.k (t-x) • f t
    have per : Function.Periodic F (2*π) := by
      intro t
      unfold F
      rw [add_sub_right_comm,pk _,pf _]
    have hv := intervalIntegral.integral_comp_add_left (a := 0) (b := 2*π) F x
    rw [add_zero,per.intervalIntegral_add_eq _ 0,zero_add] at hv
    simpa [F,Kernel.apply] using hv
  rw [eq]
  exact translated_smooth cf n cs

end PlasmaLean.Circular.Construction.Flow.CircleEquation
