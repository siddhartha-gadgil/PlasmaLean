/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRollingBall

/-! # Regular level functions for the two actual moved interfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank
namespace Mollifier
variable {O : Set Space} {x y n : Space} {d : Space → ℝ} {R K : ℝ}
  {b : Surface O}

/-- The normal used in the signed Gauss formula points inward, as
specified by `Surface.side`. A smooth defining extension is available
on both interfaces of each given device. -/
structure Level (b : Surface O) (d : Space → ℝ) : Prop where
  smooth : ContDiff ℝ 8 d
  compact : HasCompactSupport d
  front : frontier O = Set.range b.F
  vanishing : ∀ q, d (b.F q) = 0
  normal : ∀ q, gradient d (b.F q) = b.n q

theorem Level.rolling (g : Level b d) : ∃ R, Rolling O R := by
  obtain ⟨K,p,a⟩ := taylor g.smooth g.compact
  let R := (2*K)⁻¹
  have r : 0 < R := by unfold R; positivity
  have m : 2*R*K ≤ 1 := by unfold R; field_simp; exact le_rfl
  have z : b.F 0 ∈ frontier O := g.front.symm ▸ mem_range_self 0
  refine ⟨R,r,?_,?_,b.regular.op,b.regular.bd,?_⟩
  · by_contra h
    have e : frontier O = ∅ := by rw [not_nonempty_iff_eq_empty.mp h,frontier_empty]
    rw [e] at z
    exact z
  · intro e
    have t : frontier O = ∅ := by rw [e,frontier_univ]
    rw [t] at z
    exact z
  intro x hx
  rw [g.front] at hx
  obtain ⟨q,rfl⟩ := hx
  have s := b.side q (b.n q) (by rw [real_inner_self_eq_norm_sq,b.unit,one_pow]; norm_num)
  have t (y : Space) (hy : y ∈ frontier O) : |⟪b.n q,y-b.F q⟫| ≤ K * ‖y-b.F q‖^2 := by
    rw [g.front] at hy
    obtain ⟨v,rfl⟩ := hy
    rw [← g.normal]
    exact a _ _ (g.vanishing _) (g.vanishing _)
  obtain ⟨i,j⟩ := paired_balls b.regular.op r m (b.unit _) t s.1 s.2
  refine ⟨-b.n q,by rw [norm_neg,b.unit],?_,j⟩
  rwa [smul_neg,sub_neg_eq_add]

theorem level_moved {Ψ : Space ≃ₜ Space} {f : CurvedFace}
    (r : RegularMove Ψ) (o : f.Outward (PhaseData.core f.R f.z))
    (axis : Axis.circle 0 ∈ PhaseData.core f.R f.z) (ci : IsCompact (closure (PhaseData.core f.R f.z)))
    (e : Ψ '' PhaseData.core f.R f.z = O) (op : Cuts.Regular O)
    (j : ∀ q, movedPoint Ψ f q ∈ frontier O) :
    ∃ d, Level (moved r o axis ci e op j) d := by
  obtain ⟨d,c,k,_,a⟩ := r.defining f isClosed_empty (by simp)
  refine ⟨d,c,k,?_,fun q => (a q).1,fun q => (a q).2⟩
  change frontier O = Set.range (movedPoint Ψ f)
  apply Subset.antisymm
  · rw [← e,← Ψ.image_frontier]
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨q,rfl⟩ := frontier_core o hx
    exact ⟨q,rfl⟩
  exact range_subset_iff.mpr j

variable {τ β : ℝ} (v : Device τ β)

theorem inner_level : ∃ d, Level (innerFace v) d := level_moved _ _ _ _ _ _ _
theorem outer_level : ∃ d, Level (outerFace v) d := level_moved _ _ _ _ _ _ _

theorem inner_rolling : ∃ R, Rolling (PhaseData.core v.v.R v.v.z) R := by
  obtain ⟨_,l⟩ := inner_level v
  exact l.rolling

theorem outer_rolling : ∃ R, Rolling (PhaseData.core v.v.S v.v.w) R := by
  obtain ⟨_,l⟩ := outer_level v
  exact l.rolling

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
