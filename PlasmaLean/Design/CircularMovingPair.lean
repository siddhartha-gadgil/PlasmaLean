/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraph
public import PlasmaLean.Design.CircularGapThreePencil

/-! # Two pressure graphs from the same analytic Newton iteration -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval NNReal

open Metric




def PairInput (D C r R freq x y left right : ℝ) :=
  ∃ (q : Plan) (u : Setup q) (w : Allowed q freq)
    (A B J K Q : ℝ) (b : ℂ),
    4 ≤ q.ρ ∧ 0 < Q ∧ r ≤ 1/Q ∧ 1/Q ≤ R ∧
    u.Initial freq ∧ u.Prepared w ∧
    (∀ z ∈ ball (0:ℂ) q.ρ, (u.seed z).b = b) ∧
    u.FirstBounds w D A B J K Q (fun z => (y:ℂ)+(z-1)*D-freq) ∧
    q.run.budget.tailFactor*q.e^2 + Setup.firstCost (w.atStep 0) A B J K Q * D^2 ≤ C*D^2 ∧
    u.SliceAt freq 1 left ∧ u.SliceAt freq (1+(x-y)/D) right

theorem pair_family {D C r R freq : ℝ} {s : Set ℝ} {P : ℝ → ℝ}
    (data : ∀ x ∈ s, ∀ y ∈ s, y < x → x-y ≤ D ∧ PairInput D C r R freq x y (P y) (P x)) :
    PencilFamily D C r R P s := by
  intro x hx y hy lt
  obtain ⟨le,q,u,w,A,B,J,K,Q,b,rad,pq,lo,hi,init,prep,seed,bd,cost,st,en⟩ := data x hx y hy lt
  obtain ⟨G,g0,gs,gu⟩ := Setup.iterate init prep
  have h : u.Sequence w G := ⟨g0,gs,gu⟩
  obtain ⟨F,hol,lim⟩ := h.period_limit seed
  have sub : ball (0:ℂ) 4 ⊆ ball (0:ℂ) q.ρ := ball_subset_ball rad
  refine ⟨le,F,b-((y:ℂ)-freq)/Q,1/Q,lo,hi,?_,?_,hol.mono sub,?_⟩
  · simpa only [Complex.ofReal_one] using h.slice_period st (lim _ st.1).2
  · simpa only [Complex.ofReal_add,Complex.ofReal_one] using h.slice_period en (lim _ en.1).2
  intro z hz
  have d := (h.period_affine pq seed bd (sub hz) (lim _ (sub hz)).2).trans cost
  rw [show b - ((y:ℂ)-freq)/Q + (z-1)*((-(D*(1/Q)):ℝ):ℂ) =
      b - ((y:ℂ)+(z-1)*D-freq)/Q by push_cast; ring]
  exact d

end PlasmaLean.Circular.CoilControl.Newton
