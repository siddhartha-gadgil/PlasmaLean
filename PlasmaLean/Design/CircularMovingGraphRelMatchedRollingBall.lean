/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRollingTaylor

/-! # Tangent balls lie on the prescribed sides -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace
open Fields.QSRank
namespace Mollifier
variable {O : Set Space} {x y n : Space} {d : Space → ℝ} {R K : ℝ}

theorem ball_side {U : Set Space} (a : ‖n‖ = 1) (p : 0 < R)
    (e : ∀ᶠ z in Prompt.cone n, x + z.1 • z.2 ∈ U) :
    (ball (x+R • n) R ∩ U).Nonempty := by
  have t : Tendsto (fun r : ℝ => (r,n)) (𝓝[>] (0:ℝ)) (Prompt.cone n) :=
    tendsto_id.prodMk tendsto_const_nhds
  have h₀ : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s ∧ s < R := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p)] with y i j
    exact ⟨i,j⟩
  obtain ⟨s,h,k,j⟩ := ((t.eventually e).and h₀).exists
  refine ⟨x + s • n,?_,h⟩
  rw [mem_ball,axial a,abs_of_nonpos (sub_nonpos.mpr (show s < R from j).le)]
  linarith only [show 0 < s from k]

theorem paired_balls (o : IsOpen O) (p : 0 < R) (k : 2*R*K ≤ 1) (a : ‖n‖ = 1)
    (b : ∀ y ∈ frontier O, |⟪n,y-x⟫| ≤ K * ‖y-x‖^2)
    (i : ∀ᶠ z in Prompt.cone n, x + z.1 • z.2 ∈ O)
    (j : ∀ᶠ z in Prompt.cone (-n), x + z.1 • z.2 ∉ closure O) :
    ball (x+R • n) R ⊆ O ∧ ball (x+R • (-n)) R ⊆ Oᶜ := by
  have t {v : Space} (m : ‖v‖ = 1)
      (l : ∀ y ∈ frontier O, |⟪v,y-x⟫| ≤ K * ‖y-x‖^2) :
      ball (x+R • v) R ⊆ O ∪ (closure O)ᶜ := by
    intro y hy
    by_cases g : y ∈ closure O
    · left
      exact by_contra fun e => tangent_ball p k m (l y (by rw [o.frontier_eq]; exact ⟨g,e⟩)) hy
    exact Or.inr g
  have d : Disjoint O (closure O)ᶜ := disjoint_left.mpr
    fun _ h e => e (subset_closure h)
  have z : ‖-n‖ = 1 := by rwa [norm_neg]
  have u := t z (fun y hy => by rw [inner_neg_left,abs_neg]; exact b y hy)
  rw [union_comm] at u
  exact ⟨(convex_ball _ _).isPreconnected.subset_left_of_subset_union o
    isClosed_closure.isOpen_compl d (t a b) (ball_side a p i),
    ((convex_ball _ _).isPreconnected.subset_left_of_subset_union
      isClosed_closure.isOpen_compl o d.symm u (ball_side (U:=(closure O)ᶜ) z p j)).trans
      (compl_subset_compl.mpr subset_closure)⟩

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
