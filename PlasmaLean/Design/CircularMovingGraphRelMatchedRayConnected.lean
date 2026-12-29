/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRayNeighbourhood

/-! # Moving all moments through a connected open set -/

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


variable {U : Set Space} {x y : Space} {ψ φ : Space → ℝ} {f : Space → Space}

/-- No common convex neighbourhood of the endpoints is required. -/
theorem connected_move (o : IsOpen U) (k : IsPreconnected U)
    (a : Near U x ψ) (b : Near U y φ) (h : Load f) :
    Resolves U (fun z => deposit ψ f z - deposit φ f z) := by
  let P := fun x y => ∀ ψ φ, Near U x ψ → Near U y φ →
    Resolves U (fun z => deposit ψ f z - deposit φ f z)
  have hx : x ∈ U := by
    obtain ⟨_,_,_,s,m,_⟩ := a.patch
    exact s m
  have hy : y ∈ U := by
    obtain ⟨_,_,_,s,m,_⟩ := b.patch
    exact s m
  suffices P x y from this ψ φ a b
  refine k.induction₂ P ?_ ?_ ?_ hx hy
  · intro p hp
    obtain ⟨r,t,s⟩ := Metric.isOpen_iff.mp o p hp
    obtain ⟨ρ,g,l⟩ := anchor_in isOpen_ball (mem_ball_self t (x := p))
    have n : Near U p ρ := ⟨g,_,isOpen_ball,convex_ball _ _,s,mem_ball_self t,l⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p t)] with q hq
    intro ψ φ A B
    have m : Near U q ρ := ⟨g,_,isOpen_ball,convex_ball _ _,s,hq,l⟩
    exact (move_at A n h).trans (move_at m B h)
  · intro p q r _ hq _ L R ψ φ A B
    obtain ⟨ρ,n⟩ := nearby o hq
    exact (L _ _ A n).trans (R _ _ n B)
  · intro p q _ _ L ψ φ A B
    exact (L _ _ B A).reverse

end Ray

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
