/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditWindingJets

/-! # Common bounds up through the first derivative in all variables -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric
open scoped Interval

namespace WindingAudit

variable {ρ s C : ℝ} {J : Lift}

structure Holomorphic (J : Lift) (ρ s : ℝ) : Prop where
  x : ∀ z ∈ strip s, AnalyticOnNhd ℂ (fun t => (J t).X z) (ball 0 ρ)
  w : ∀ z ∈ strip s, AnalyticOnNhd ℂ (fun t => (J t).W z) (ball 0 ρ)
  b : AnalyticOnNhd ℂ (fun t => (J t).b) (ball 0 ρ)
  c : AnalyticOnNhd ℂ (fun t => (J t).c) (ball 0 ρ)

structure Uniform (J : Lift) (ρ s C : ℝ) : Prop where
  b : Jet (fun t _ => (J t).b) ρ s C
  c : Jet (fun t _ => (J t).c) ρ s C
  x : Jet (fun t => disp (J t)) ρ s C
  w : Jet (fun t => remainder (J t)) ρ s C

theorem uniform (p : 0 < ρ) (hs : 0 < s) (j : Holomorphic J ρ s)
    (h : ∀ t ∈ ball (0:ℂ) ρ, AnalyticOnNhd ℂ (J t).X (strip s) ∧
      AnalyticOnNhd ℂ (J t).W (strip s) ∧ Values (J t) (s/2) C) :
    Uniform J (ρ/2) (s/2/2) (price ρ (s/2) C) := by
  have k : strip (s/2) ⊆ strip s := fun _ => smaller (half_le_self hs.le)
  refine ⟨jet p (half_pos hs) _ (fun _ _ _ _ => analyticAt_const)
    (fun _ _ => j.b) (fun _ a _ _ => (h _ a).2.2.b),
    jet p (half_pos hs) _ (fun _ _ _ _ => analyticAt_const)
    (fun _ _ => j.c) (fun _ a _ _ => (h _ a).2.2.c),
    jet p (half_pos hs) _ ?_ ?_ (fun _ a => (h _ a).2.2.x),
    jet p (half_pos hs) _ ?_ ?_ (fun _ a => (h _ a).2.2.w)⟩
  · exact fun _ a _ v => ((h _ a).1 _ (k v)).sub analyticAt_fst
  · exact fun _ a _ v => (j.x _ (k a) _ v).sub analyticAt_const
  · exact fun _ a _ v => ((h _ a).2.1 _ (k v)).sub
      ((analyticAt_const.mul analyticAt_fst).add (analyticAt_const.mul analyticAt_snd))
  · exact fun _ a _ v => (j.w _ (k a) _ v).sub
      (((j.b _ v).mul analyticAt_const).add ((j.c _ v).mul analyticAt_const))

end WindingAudit
end PlasmaLean.Circular.CoilControl.Newton
