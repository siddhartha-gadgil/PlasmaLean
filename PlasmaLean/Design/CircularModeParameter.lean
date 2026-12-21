/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularModeCoeff
public import Mathlib.Analysis.Complex.Liouville


/-! # Holomorphic dependence of a Fourier coefficient -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Real

open Metric MeasureTheory Filter Set Topology

theorem coeff_diff {f : ℂ × ℂ → ℂ} {s : ℝ} (hs : 0 < s)
    (hf : ∀ z : ℂ × ℂ, |z.1.im| < s → |z.2.im| < s → DifferentiableAt ℂ f z)
    (j : ℤ) {y : ℂ} (hy : |y.im| < s) :
    DifferentiableAt ℂ (fun w : ℂ => coeff1 (fun x : ℝ => f (x,w)) j) y := by
  let F := fun (w : ℂ) (x : ℝ) => f (x,w) * Complex.exp (-Complex.I*j*x)
  let D := fun (w : ℂ) (x : ℝ) => deriv (fun z => F z x) w
  have ct (z : ℂ × ℝ) (hz : |z.1.im| < s) :
      ContinuousAt (Function.uncurry F) z := by
    have a := (hf (z.2,z.1) (by simpa using hs) hz).continuousAt
    exact (a.comp (f := fun p : ℂ × ℝ => ((p.2:ℂ),p.1)) (by fun_prop)).mul
      (show ContinuousAt (fun p : ℂ × ℝ => Complex.exp (-Complex.I*j*p.2)) z by fun_prop)
  have c (w : ℂ) (hw : |w.im| < s) : Continuous (F w) :=
    continuous_iff_continuousAt.mpr fun x =>
      (ct (w,x) hw).comp (f := fun t : ℝ => (w,t)) (by fun_prop)
  have d (w : ℂ) (hw : |w.im| < s) (x : ℝ) :
      DifferentiableAt ℂ (fun z => F z x) w :=
    ((hf (x,w) (by simpa using hs) hw).comp w
      (f := fun a : ℂ => ((x:ℂ),a)) (by fun_prop)).mul_const _
  have nb : {w : ℂ | |w.im| < s} ∈ 𝓝 y :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds hy
  have dm : Measurable (D y) := by
    let q := fun (w : ℂ) (x : ℝ) =>
      if |w.im| < s then (w-y)⁻¹ • (F w x - F y x) else 0
    refine measurable_of_tendsto_metrizable' (f := q) (𝓝[≠] y) ?_ (tendsto_pi_nhds.mpr ?_)
    · intro w
      by_cases hw : |w.im| < s
      · simp only [q, ite_eq_left hw]
        exact ((continuous_const (y := (w-y)⁻¹)).smul ((c w hw).sub (c y hy))).measurable
      · simp only [q, ite_eq_right hw]
        exact measurable_const
    · intro x
      apply (d y hy x).hasDerivAt.tendsto_slope.congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds nb] with w hw
      exact (ite_eq_left (show |w.im| < s from hw)).symm
  obtain ⟨r,hr,inside⟩ := nhds_basis_closedBall.mem_iff.mp nb
  obtain ⟨C,bd⟩ := ((isCompact_closedBall y r).prod
    (isCompact_uIcc (a := (0:ℝ)) (b := 2*π))).exists_bound_of_continuousOn
      (f := Function.uncurry F) (fun z hz => (ct z (inside hz.1)).continuousWithinAt)
  have sm (w : ℂ) (hw : w ∈ ball y (r/2)) (z : ℂ) (hz : z ∈ closedBall w (r/2)) :
      z ∈ closedBall y r := by
    rw [mem_closedBall] at hz ⊢
    linarith [mem_ball.mp hw,dist_triangle z w y]
  unfold coeff1
  apply DifferentiableAt.const_mul
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (bound := fun _ => C/(r/2))
    (ball_mem_nhds y (half_pos hr)) ?_ ((c y hy).intervalIntegrable _ _)
    dm.aestronglyMeasurable ?_ intervalIntegrable_const ?_).2.differentiableAt
  · filter_upwards [nb] with w hw
    exact (c w hw).aestronglyMeasurable
  · filter_upwards with x hx w hw
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr)
      (f := fun z => F z x)
    · apply DifferentiableOn.diffContOnCl
      exact fun z hz => (d z (inside (sm w hw z (closure_ball_subset_closedBall hz))) x).differentiableWithinAt
    · exact fun z hz => bd (z,x) ⟨sm w hw z (sphere_subset_closedBall hz),uIoc_subset_uIcc hx⟩
  · filter_upwards with x _ w hw
    exact (d w (inside (sm w hw w (mem_closedBall_self (half_pos hr).le))) x).hasDerivAt

end PlasmaLean.Circular.CoilControl.Newton
