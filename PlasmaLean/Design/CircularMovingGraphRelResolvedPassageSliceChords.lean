/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitTracking

/-! # Parallel chords at a regular level -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
namespace Matched
namespace Resolved
namespace Orbit
namespace Magnetic
namespace Passage

/-- A regular level has two sides in every ball centred on it. -/
theorem both_sides {g : Space → ℝ} {x : Space}
    (z : g x = 0) (n : gradient g x ≠ 0) {r : ℝ} (p : 0 < r) :
    (∃ a ∈ ball x r, g a < 0) ∧ ∃ b ∈ ball x r, 0 < g b := by
  have h : fderiv ℝ g x ≠ 0 := by
    intro h
    apply n
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [inner_gradient_left, h]
    rfl
  constructor
  · by_contra! k
    have e : IsLocalMin g x := by
      filter_upwards [ball_mem_nhds x p] with y hy
      rw [z]
      exact k y hy
    exact h e.fderiv_eq_zero
  · by_contra! k
    have e : IsLocalMax g x := by
      filter_upwards [ball_mem_nhds x p] with y hy
      rw [z]
      exact k y hy
    exact h e.fderiv_eq_zero

/-- A ball of parallel chords crossing a whole interval of levels. -/
theorem crossing_segments {g : Space → ℝ} {x : Space} {V : Set Space}
    (m : ContDiff ℝ ∞ g) (z : g x = 0) (n : gradient g x ≠ 0)
    (o : IsOpen V) (u : x ∈ V) :
    ∃ a v : Space, ∃ r > (0:ℝ), ∃ δ > (0:ℝ), ∃ C > (0:ℝ),
      ∀ y ∈ ball a r, g y ≤ -δ ∧ δ ≤ g (y+v) ∧
      ∀ t ∈ Icc (0:ℝ) 1, y + t • v ∈ V ∧ fderiv ℝ g (y + t • v) v ≤ C := by
  obtain ⟨R,p,hR⟩ := nhds_basis_closedBall.mem_iff.mp (o.mem_nhds u)
  obtain ⟨⟨a,ha,ga⟩,⟨b,hb,gb⟩⟩ := both_sides z n p
  let v := b - a
  have ab : a + v = b := by simp [v]
  let δ := min (-g a) (g b) / 2
  have d : 0 < δ := half_pos (lt_min (neg_pos.mpr ga) gb)
  have l : g a < -δ := by
    unfold δ
    linarith [min_le_left (-g a) (g b)]
  have r : δ < g (a+v) := by
    rw [ab]
    unfold δ
    linarith [min_le_right (-g a) (g b)]
  have ap : Continuous (fun y : Space => y + v) := continuous_id.add continuous_const
  have c : ∀ᶠ y in 𝓝 a,
      y ∈ ball x R ∧ y+v ∈ ball x R ∧ g y < -δ ∧ δ < g (y+v) :=
    by
      have hb' : a + v ∈ ball x R := by rwa [ab]
      filter_upwards [isOpen_ball.mem_nhds ha,
        ap.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hb'),
        m.continuous.continuousAt.preimage_mem_nhds (gt_mem_nhds l),
        (m.continuous.comp ap).continuousAt.preimage_mem_nhds (lt_mem_nhds r)] with y i j k l
      exact ⟨i,j,k,l⟩
  obtain ⟨t,pt,ct⟩ := Metric.mem_nhds_iff.mp c
  obtain ⟨C,bC⟩ := (isCompact_closedBall x R).exists_bound_of_continuousOn
    ((m.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))).continuousOn
  refine ⟨a,v,t,pt,δ,d,max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro y hy
  obtain ⟨i,j,k,l⟩ := ct hy
  refine ⟨k.le,l.le,?_⟩
  intro s hs
  have e := (convex_closedBall x R).add_smul_sub_mem (ball_subset_closedBall i)
    (ball_subset_closedBall j) hs
  rw [add_sub_cancel_left] at e
  exact ⟨hR e,(le_abs_self _).trans ((bC _ e).trans (le_max_left _ _))⟩

end Passage
end Magnetic
end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
