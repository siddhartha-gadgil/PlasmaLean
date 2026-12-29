/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRaySuperposition

/-! # Local anchors and convex transfer -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Ray
open Vacuum QSRank


variable {U V W : Set Space} {ψ φ : Space → ℝ} {f : Space → Space} {x : Space}

theorem anchor_in (o : IsOpen U) (m : x ∈ U) :
    ∃ ψ : Space → ℝ, Anchor ψ ∧ tsupport ψ ⊆ U := by
  obtain ⟨r,p,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds m)
  let w : ContDiffBump x := ⟨r/2,r,half_pos p,half_lt_self p⟩
  refine ⟨w.normed volume,⟨w.contDiff_normed,w.hasCompactSupport_normed,w.integral_normed⟩,
    Subset.trans ?_ s⟩
  refine closure_minimal ?_ isClosed_closedBall
  intro y hy
  by_contra ny
  have t : w.rOut ≤ dist y x := (lt_of_not_ge ny).le
  exact hy (by rw [w.normed_def,w.zero_of_le_dist t,zero_div])

theorem region_convex {K L : Set Space} (c : Convex ℝ V) (k : K ⊆ V) (l : L ⊆ V) :
    region K L ⊆ V := by
  rintro z (a|⟨⟨⟨b,y⟩,s⟩,⟨⟨u,v⟩,m⟩,rfl⟩)
  · exact k a
  · exact c (k u) (l v) (sub_nonneg.mpr m.2) m.1 (sub_add_cancel _ _)

theorem Resolves.of_convex (a : Anchor ψ) (h : Balanced f) (c : Convex ℝ V) (s : V ⊆ U)
    (e : tsupport ψ ⊆ V) (d : tsupport f ⊆ V) : Resolves U f :=
  of_region a h ((region_convex c e d).trans s)

theorem convex_move (a : Anchor ψ) (b : Anchor φ) (h : Load f) (c : Convex ℝ V)
    (s : V ⊆ U) (e : tsupport ψ ⊆ V) (d : tsupport φ ⊆ V) :
    Resolves U (fun y => deposit ψ f y - deposit φ f y) :=
  .of_convex a (relocate a b h) c s e ((tsupport_sub _ _).trans
    (union_subset ((deposit_support _ _).trans e) ((deposit_support _ _).trans d)))

/-- At a point x, the anchor may be anywhere in an open convex
neighbourhood of x contained in the correction domain. -/
structure Near (U : Set Space) (x : Space) (ψ : Space → ℝ) : Prop where
  anchor : Anchor ψ
  patch : ∃ V, IsOpen V ∧ Convex ℝ V ∧ V ⊆ U ∧ x ∈ V ∧ tsupport ψ ⊆ V

theorem nearby (o : IsOpen U) (m : x ∈ U) : ∃ ψ, Near U x ψ := by
  obtain ⟨r,p,s⟩ := Metric.isOpen_iff.mp o x m
  obtain ⟨ψ,a,k⟩ := anchor_in isOpen_ball (mem_ball_self p (x := x))
  exact ⟨ψ,a,_,isOpen_ball,convex_ball _ _,s,mem_ball_self p,k⟩

theorem move_at (a : Near U x ψ) (b : Near U x φ) (h : Load f) :
    Resolves U (fun y => deposit ψ f y - deposit φ f y) := by
  obtain ⟨V,o,c,s,m,e⟩ := a.patch
  obtain ⟨W,p,d,t,n,g⟩ := b.patch
  obtain ⟨ρ,r,k⟩ := anchor_in (o.inter p) ⟨m,n⟩
  exact (convex_move a.anchor r h c s e (k.trans inter_subset_left)).trans
    (convex_move r b.anchor h d t (k.trans inter_subset_right) g)

end Ray

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
