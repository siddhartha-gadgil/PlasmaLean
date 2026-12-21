/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularInterpolation
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! # Two derivatives of a uniform limit of periodic graphs -/

public section
namespace PlasmaLean.Circular.Construction.Flow.CircleEquation
open Set Real Filter
open scoped Topology

variable {Y : ℕ → ℝ → Plane} {y : ℝ → Plane}

/-- Fix the cutoff before passing to the limit. This proves uniform
convergence through order 17 with the given order-20 budget. -/
theorem uniform_jet_limit (sm : ∀ n j : ℕ, ContDiff ℝ j (Y n))
    (per : ∀ n, Function.Periodic (Y n) (2*π))
    (bd : ∀ n j : ℕ, j ≤ 20 → ∀ t, ‖iteratedDeriv j (Y n) t‖ ≤ 1/2)
    (lim : TendstoUniformly Y y atTop) (j : ℕ) (hj : j ≤ 17) :
    ∃ f : ℝ → Plane, TendstoUniformly (fun n => iteratedDeriv j (Y n)) f atTop := by
  obtain ⟨C,hC,interp⟩ := interpolate 1 j
  let F := fun n => iteratedDeriv j (Y n)
  have cauchy (ε : ℝ) (he : 0 < ε) :
      ∃ k : ℕ, ∀ m ≥ k, ∀ n ≥ k, ∀ t, dist (F m t) (F n t) < ε := by
    obtain ⟨N,hN⟩ := exists_nat_gt (C / (ε/2))
    let A := 3*((N:ℝ)+1)^(j+1)
    have ha : 0 < A := by unfold A; positivity
    have small : C*1/((N:ℝ)+1)^1 < ε/2 := by
      rw [mul_one,pow_one,div_lt_iff₀ (by positivity)]
      linarith [(div_lt_iff₀ (half_pos he)).mp hN]
    obtain ⟨k,hk⟩ := eventually_atTop.1
      (Metric.tendstoUniformly_iff.mp lim (ε/2/A/2) (by positivity))
    refine ⟨k,?_⟩
    intro m hm n hn t
    have low (x : ℝ) : ‖(Y m - Y n) x‖ ≤ ε/2/A := by
      rw [Pi.sub_apply,← dist_eq_norm]
      have a := dist_triangle_left (Y m x) (Y n x) (y x)
      linarith [hk m hm x,hk n hn x]
    have high (x : ℝ) : ‖iteratedDeriv (1+2+j) (Y m - Y n) x‖ ≤ 1 := by
      rw [iteratedDeriv_sub (sm m _).contDiffAt (sm n _).contDiffAt]
      refine (norm_sub_le _ _).trans ?_
      linarith [bd m (1+2+j) (by omega) x,bd n (1+2+j) (by omega) x]
    have b := interp (f := Y m - Y n) ((sm m _).sub (sm n _)) ((per m).sub (per n)) high low N t
    rw [iteratedDeriv_sub (sm m j).contDiffAt (sm n j).contDiffAt] at b
    rw [dist_eq_norm]
    refine b.trans_lt ?_
    change A * (ε/2/A) + _ < ε
    rw [mul_div_cancel₀ _ ha.ne']
    linarith
  have ex (t : ℝ) : ∃ z, Tendsto (fun n => F n t) atTop (𝓝 z) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨k,hk⟩ := cauchy ε he
    exact ⟨k,fun m hm n hn => hk m hm n hn t⟩
  choose f hf using ex
  refine ⟨f,Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε he
  obtain ⟨k,hk⟩ := cauchy (ε/2) (half_pos he)
  filter_upwards [eventually_ge_atTop k] with n hn t
  apply lt_of_le_of_lt _ (half_lt_self he)
  exact le_of_tendsto ((hf t).dist tendsto_const_nhds)
    ((eventually_ge_atTop k).mono fun m hm => (hk m hm n hn t).le)

theorem uniform_c2 (sm : ∀ n j : ℕ, ContDiff ℝ j (Y n))
    (per : ∀ n, Function.Periodic (Y n) (2*π))
    (bd : ∀ n j : ℕ, j ≤ 20 → ∀ t, ‖iteratedDeriv j (Y n) t‖ ≤ 1/2)
    (lim : TendstoUniformly Y y atTop) : ContDiff ℝ 2 y := by
  obtain ⟨f,hf⟩ := uniform_jet_limit sm per bd lim 1 (by norm_num)
  obtain ⟨g,hg⟩ := uniform_jet_limit sm per bd lim 2 (by norm_num)
  have cg := hg.continuous (Eventually.of_forall
    (fun n => (sm n 2).continuous_iteratedDeriv 2 le_rfl)).frequently
  simp only [iteratedDeriv_one] at hf
  have df : ∀ t, HasDerivAt y (f t) t :=
    hasDerivAt_of_tendstoUniformly hf (Eventually.of_forall
      (fun n t => ((sm n 1).differentiable (by simp) t).hasDerivAt)) lim.tendsto_at
  have dg : ∀ t, HasDerivAt f (g t) t := by
    apply hasDerivAt_of_tendstoUniformly hg _ hf.tendsto_at
    filter_upwards with n t
    rw [show (2:ℕ) = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one]
    have b : ContDiff ℝ (1+1) (Y n) := (sm n 2).of_le (by norm_num)
    exact (b.deriv'.differentiable one_ne_zero t).hasDerivAt
  rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num,contDiff_succ_iff_deriv,
    show deriv y = f from funext fun t => (df t).deriv,contDiff_one_iff_deriv,
    show deriv f = g from funext fun t => (dg t).deriv]
  exact ⟨fun t => (df t).differentiableAt,by simp,fun t => (dg t).differentiableAt,cg⟩

end PlasmaLean.Circular.Construction.Flow.CircleEquation
