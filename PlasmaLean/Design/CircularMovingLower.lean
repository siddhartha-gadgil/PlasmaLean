/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingDrop

/-! # A lower bound for the central period from the winding gap -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric JetData
open scoped ContDiff Interval NNReal

theorem SurfacePair.lower {D C r R f x y m M : ℝ} {L T : GaugeSurface m M}
    (h : SurfacePair D C r R f x y L T) (pm : 0 < m) (pM : 0 < M)
    (close : |y-f| ≤ D) : r*|y-f| ≤ |L.period f| + C*D^2 := by
  obtain ⟨q,A,B,J,Q,g,w,pq,lo,hi,he,hv,cost,tube,l,t⟩ := h
  have e := g.bounds close
  obtain ⟨G,i,s,up⟩ := Setup.iterate (e.initial he hv) (tube.prepared w)
  have h : g.setup.Sequence w G := ⟨i,s,up⟩
  have seed : ∀ z ∈ ball (0:ℂ) q.ρ, (g.setup.seed z).b = 0 := fun _ _ => rfl
  obtain ⟨F,_,lim,graph⟩ := h.period_graph seed
  have mem : ((1:ℝ):ℂ) ∈ ball (0:ℂ) q.ρ := by rw [g.radius]; norm_num [mem_ball]
  have an : L.AnalyticPeriod f (F (1:ℝ)).re :=
    graph (by funext a; exact Complex.ofReal_re a.1) mem l
  have val := L.period_eq pm pM (L.of_analytic an)
  have est := (h.period_affine pq seed (e.firstBounds w) mem (lim _ mem).2).trans cost
  simp only [Complex.ofReal_one,sub_self,zero_mul,add_zero,zero_sub,sub_neg_eq_add,
    ← Complex.ofReal_sub,← Complex.ofReal_div] at est
  rw [Complex.ofReal_one] at val
  have real := (Complex.abs_re_le_norm _).trans est
  rw [Complex.add_re,Complex.ofReal_re,← val] at real
  have le := abs_sub ((L.period f)+(y-f)/Q) (L.period f)
  rw [add_sub_cancel_left,abs_div,abs_of_pos pq] at le
  calc
    _ ≤ 1/Q*|y-f| := mul_le_mul_of_nonneg_right lo (abs_nonneg _)
    _ = |y-f|/Q := by ring
    _ ≤ _ := by linarith

end PlasmaLean.Circular.CoilControl.Newton
