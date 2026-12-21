/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularScaledInverse

/-! # Uniform local control of the potential under a change of angular coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Real Topology Filter Metric

theorem scaled_composition {ι : Type*} {W : Angular} {σ s : ℝ}
    (a : AnalyticOnNhd ℂ W (strip σ)) (hs : 0 < σ) (ps : 0 < s)
    (A : ι → Angular) (e : ι → ℝ) (small : ∀ i, e i < σ/8)
    (near : ∀ i z, z ∈ strip s → dist (A i z) z.1 ≤ e i) (x : ℝ × ℝ) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ ball (embedPoint x) r ⊆ strip s ∧
      ∀ i, ∀ z ∈ ball (embedPoint x) r, (A i z,z.2) ∈ strip σ ∧
        dist (W (A i z,z.2)) (W z) ≤ M*e i := by
  let c := embedPoint x
  have sub : closedBall c (σ/2) ⊆ strip σ := by
    intro z hz
    have hc : c ∈ strip (σ-σ/2) := by simp [c,embedPoint,strip,sub_half,half_pos hs]
    rw [mem_closedBall,dist_eq_norm] at hz
    simpa only [add_sub_cancel] using strip_add hc hz
  have cont : ContinuousOn (fderiv ℂ W) (closedBall c (σ/2)) :=
    fun z hz => (a z (sub hz)).fderiv.continuousAt.continuousWithinAt
  obtain ⟨B,bd⟩ := (isCompact_closedBall c (σ/2)).exists_bound_of_continuousOn cont
  obtain ⟨r,pr,inc⟩ := isOpen_iff.mp (strip_open s) c (by simp [c,embedPoint,strip,ps])
  have narrow : ball c (min r (σ/4)) ⊆ strip s :=
    (ball_subset_ball (min_le_left _ _)).trans inc
  refine ⟨min r (σ/4),max 1 B,by positivity,by positivity,narrow,?_⟩
  intro i z hz
  have close : dist (A i z,z.2) z ≤ e i := by
    simpa [Prod.dist_eq] using near i z (narrow hz)
  have dz : dist z c < σ/4 := (mem_ball.mp hz).trans_le (min_le_right _ _)
  have orig : z ∈ closedBall c (σ/2) := mem_closedBall.mpr (by linarith)
  have moved : (A i z,z.2) ∈ closedBall c (σ/2) :=
    mem_closedBall.mpr ((dist_triangle _ z _).trans (by linarith [small i]))
  refine ⟨sub moved,?_⟩
  have lip := (convex_closedBall c (σ/2)).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (a _ (sub hy)).differentiableAt) bd orig moved
  rw [dist_eq_norm] at close ⊢
  exact lip.trans (mul_le_mul (le_max_right _ _) close (norm_nonneg _) (by positivity))

end PlasmaLean.Circular.CoilControl.Newton
