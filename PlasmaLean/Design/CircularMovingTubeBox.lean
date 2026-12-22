/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTwistLower
public import PlasmaLean.Design.CircularMovingTubeValues

/-! # Uniform control of the pressure functions off the central graph -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric JetData
open scoped Interval

namespace MetricSheet

open Setup

variable {t m M β N μ r C D A B J Q x y L δ E : ℝ} {q : Plan} {S T : MetricSheet t m M β}

structure Box (q : Plan) (s : ℝ) (z : Angles) (v : State5) : Prop where
  mem : (v.1,z.2) ∈ strip s
  jac : v.2.2.1 ≠ 0
  first : ‖v.2.1‖ ≤ 1
  second : ‖v.2.2.2.1‖ ≤ 1
  size : ‖v.2.2.1‖ ≤ 2
  close : ‖v.2.2.1-1‖ ≤ 4*q.r
  mom : ‖momentum v‖ ≤ 4*q.r

theorem box_of_dist {s : ℝ} {v : State5} {z : Angles}
    (room : q.s+2*q.r ≤ s) (small : 4*q.r ≤ 1) (hz : z ∈ strip q.s)
    (le : dist v (z.1,0,1,0,0) ≤ 2*q.r) : Box q s z v := by
  have pr := q.hr
  simp only [Prod.dist_eq,max_le_iff,dist_zero_right] at le
  obtain ⟨x,f,j,g,k⟩ := le
  rw [dist_eq_norm] at j
  have low : 1/2 ≤ ‖v.2.2.1‖ := by
    have a := norm_sub_norm_le (1:ℂ) v.2.2.1
    rw [norm_one,norm_sub_rev] at a
    linarith
  have high := norm_sub_norm_le v.2.2.1 (1:ℂ)
  rw [norm_one] at high
  refine ⟨?_,norm_pos_iff.mp (by linarith),by linarith,by linarith,by linarith,by linarith,?_⟩
  · rw [dist_eq_norm] at x
    have b := (Complex.abs_im_le_norm _).trans x
    rw [Complex.sub_im] at b
    exact ⟨by linarith [abs_sub_abs_le_abs_sub v.1.im z.1.im,hz.1],by linarith [hz.2]⟩
  rw [Setup.momentum,norm_div,div_le_iff₀ (by linarith)]
  linarith [mul_le_mul_of_nonneg_left low pr.le]

end MetricSheet
end PlasmaLean.Circular.CoilControl.Newton
