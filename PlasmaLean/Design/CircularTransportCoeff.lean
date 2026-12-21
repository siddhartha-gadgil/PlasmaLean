/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularModeExpand
public import Mathlib.Analysis.Complex.Liouville


/-! # Holomorphic dependence of two-angle coefficients on the pressure disc -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Real

open Metric MeasureTheory Filter Set Topology

theorem coeff1_parameter {ρ C : ℝ} {f : ℂ → ℝ → ℂ}
    (cf : ∀ t ∈ ball (0:ℂ) ρ, Continuous (f t))
    (bd : ∀ t ∈ ball (0:ℂ) ρ, ∀ x, ‖f t x‖ ≤ C)
    (hol : ∀ x, DifferentiableOn ℂ (fun t => f t x) (ball 0 ρ)) (j : ℤ) :
    DifferentiableOn ℂ (fun t => coeff1 (f t) j) (ball 0 ρ) := by
  classical
  intro y hy
  apply DifferentiableAt.differentiableWithinAt
  let F := fun (w : ℂ) (x : ℝ) => f w x * Complex.exp (-Complex.I*j*x)
  let D := fun (w : ℂ) (x : ℝ) => deriv (fun z => F z x) w
  have c (w : ℂ) (hw : w ∈ ball 0 ρ) : Continuous (F w) :=
    (cf w hw).mul (by fun_prop)
  have d (w : ℂ) (hw : w ∈ ball 0 ρ) (x : ℝ) :
      DifferentiableAt ℂ (fun z => F z x) w :=
    ((hol x).differentiableAt (isOpen_ball.mem_nhds hw)).mul_const _
  have nb : ball (0:ℂ) ρ ∈ 𝓝 y := isOpen_ball.mem_nhds hy
  have dm : Measurable (D y) := by
    let q := fun (w : ℂ) (x : ℝ) =>
      if w ∈ ball 0 ρ then (w-y)⁻¹ • (F w x - F y x) else 0
    refine measurable_of_tendsto_metrizable' (f := q) (𝓝[≠] y) ?_ (tendsto_pi_nhds.mpr ?_)
    · intro w
      by_cases hw : w ∈ ball 0 ρ
      · simp only [q, ite_eq_left hw]
        exact ((continuous_const (y := (w-y)⁻¹)).smul ((c w hw).sub (c y hy))).measurable
      · simp only [q, ite_eq_right hw]
        exact measurable_const
    · intro x
      apply (d y hy x).hasDerivAt.tendsto_slope.congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds nb] with w hw
      exact (ite_eq_left (show w ∈ ball 0 ρ from hw)).symm
  obtain ⟨r,hr,inside⟩ := nhds_basis_closedBall.mem_iff.mp nb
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
  · filter_upwards with x _ w hw
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr)
      (f := fun z => F z x)
    · apply DifferentiableOn.diffContOnCl
      exact fun z hz => (d z (inside (sm w hw z (closure_ball_subset_closedBall hz))) x).differentiableWithinAt
    · intro z hz
      have re : (-Complex.I*j*x).re = 0 := by simp [Complex.mul_re,Complex.mul_im]
      unfold F
      rw [norm_mul,Complex.norm_exp,re,Real.exp_zero,mul_one]
      exact bd z (inside (sm w hw z (sphere_subset_closedBall hz))) x
  · filter_upwards with x _ w hw
    exact (d w (inside (sm w hw w (mem_closedBall_self (half_pos hr).le))) x).hasDerivAt

theorem coeff_parameter {ρ s A : ℝ} {f : ℂ → Angles → ℂ} (ps : 0 < s)
    (hf : ∀ t ∈ ball (0:ℂ) ρ, StripFunction s A (f t))
    (hol : ∀ x y : ℝ, DifferentiableOn ℂ (fun t => f t (x,y)) (ball 0 ρ))
    (k : Mode) : DifferentiableOn ℂ (fun t => coeff2 (f t) k) (ball 0 ρ) := by
  apply coeff1_parameter (f := fun t y => row (f t) k.1 y)
    (C := A*Real.exp (-(s/2*|(k.1:ℝ)|)))
  · intro t ht
    apply continuous_iff_continuousAt.mpr
    intro y
    exact ((hf t ht).row_diff ps k.1 y (by simp [ps])).continuousAt.comp (by fun_prop)
  · intro t ht y
    have h := hf t ht
    have hy : |(y:ℂ).im| < s := by simp [ps]
    exact coeff_bound (f := fun x => f t (x,y))
      (fun x hx => (h.hol (x,y) ⟨hx,hy⟩).comp x (by fun_prop)) (fun x => h.pa x y)
      (fun x hx => h.bound (x,y) ⟨hx,hy⟩) (half_pos ps) (by linarith) _
  · intro y
    refine coeff1_parameter (f := fun t x => f t (x,y)) (C := A) ?_ ?_ (fun x => hol x y) _
    · intro t ht
      apply continuous_iff_continuousAt.mpr
      intro x
      exact ((hf t ht).hol (x,y) (by simp [strip,ps])).continuousAt.comp
        (f := fun u : ℝ => ((u:ℂ),(y:ℂ))) (by fun_prop)
    · exact fun t ht x => (hf t ht).bound (x,y) (by simp [strip,ps])

end PlasmaLean.Circular.CoilControl.Newton
