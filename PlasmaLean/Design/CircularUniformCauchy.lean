/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCauchyReal


/-! # Uniform bounds on the solution of the analytic Cauchy problem -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Cauchy

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  {A : U → (U →L[ℂ] V) →L[ℂ] V} {f : U → V} {x : U} {r M : ℝ}
open Metric Filter Topology

theorem Data.bound (h : Data A f x r M) {p : U × ℂ}
    (hp : p ∈ ball (x,0) (radius r M)) : ‖solution A f p‖ ≤ 2*M := by
  have su := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_right M
  have bd := fun n => h.major n p hp
  have sn := Summable.of_nonneg_of_le (fun n => norm_nonneg _) bd su
  refine (norm_tsum_le_tsum_norm sn).trans
    ((sn.tsum_le_tsum bd su).trans_eq ?_)
  rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

omit [CompleteSpace V] in
private theorem derivative_bound {g : U → V} (pr : 0 < r)
    (d : DifferentiableOn ℂ g (ball x r)) (b : ∀ y ∈ ball x r, ‖g y‖ ≤ M)
    {y : U} (hy : y ∈ ball x (r/2)) : ‖fderiv ℂ g y‖ ≤ 4*M/r := by
  have sub : ball y (r/2) ⊆ ball x r := by
    intro z hz
    rw [mem_ball] at hy hz ⊢
    linarith [dist_triangle z y x]
  rw [show 4*M/r = 2*M/(r/2) by ring]
  apply Complex.norm_fderiv_le_div_of_mapsTo_ball (d.mono sub) _ (half_pos pr)
  intro z hz
  rw [mem_closedBall,dist_eq_norm]
  exact (norm_sub_le _ _).trans ((add_le_add (b z (sub hz)) (b y (sub (mem_ball_self
    (half_pos pr))))).trans_eq (two_mul M).symm)

theorem Data.bounds (h : Data A f x r M) {p : U × ℂ}
    (hp : p ∈ ball (x,0) (radius r M/32)) :
    ‖solution A f p‖ ≤ 2*M ∧ ‖fderiv ℂ (solution A f) p‖ ≤ 64*M/radius r M ∧
      ‖fderiv ℂ (fderiv ℂ (solution A f)) p‖ ≤ 4096*M/(radius r M)^2 := by
  have pr := h.positive
  have d := h.smooth.differentiableOn (by norm_num)
  have dd := (h.smooth.fderiv_of_isOpen isOpen_ball
    (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).differentiableOn one_ne_zero
  have b (z) (hz : z ∈ ball (x,0) (radius r M/8)) :=
    h.bound (ball_subset_ball (by linarith : radius r M/8 ≤ radius r M) hz)
  have db (z) (hz : z ∈ ball (x,0) (radius r M/8/2)) :=
    derivative_bound (by positivity) d b hz
  refine ⟨b p (ball_subset_ball (by linarith) hp),?_,?_⟩
  · exact (db p (ball_subset_ball (by linarith) hp)).trans_eq (by ring)
  · have k := derivative_bound (by positivity) (dd.mono (ball_subset_ball
      (by linarith : radius r M/8/2 ≤ radius r M/8))) db
      (ball_subset_ball (by linarith : radius r M/32 ≤ radius r M/8/2/2) hp)
    exact k.trans_eq (by ring)

end PlasmaLean.Circular.Construction.Flow.Cauchy
