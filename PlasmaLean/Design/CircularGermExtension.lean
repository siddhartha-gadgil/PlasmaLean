/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGermGlue
public import PlasmaLean.Design.CircularGermLocal

/-! # Global periodic complexification of a real analytic function of two angles -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open Metric

theorem periodic_complexification (b : Label) (ha : AnalyticOnNhd ℝ b univ)
    (pa : ∀ x y, b (x+2*π,y) = b (x,y)) (pu : ∀ x y, b (x,y+2*π) = b (x,y)) :
    ∃ F : Angular, (∀ z, F (embedPoint z) = (b z : ℂ)) ∧
      (∀ x y, F (x+2*π,y) = F (x,y)) ∧ (∀ x y, F (x,y+2*π) = F (x,y)) ∧
      ∀ z, ∀ᶠ w in 𝓝 (embedPoint z), DifferentiableAt ℂ F w := by
  refine ⟨complexify b,?_,?_,?_,?_⟩
  · intro z
    obtain ⟨r,hr,F,p⟩ := local_patch (ha z trivial)
    exact (p.agree (mem_ball_self hr)).trans (p.eq z (mem_ball_self hr))
  · intro x y
    have h : ∀ z, b (z+((2*π,0):ℝ × ℝ)) = b z := fun ⟨u,v⟩ => by simpa using pa u v
    simpa [embedPoint] using complexify_period h (x,y)
  · intro x y
    have h : ∀ z, b (z+((0,2*π):ℝ × ℝ)) = b z := fun ⟨u,v⟩ => by simpa using pu u v
    simpa [embedPoint] using complexify_period h (x,y)
  · intro z
    obtain ⟨r,hr,F,p⟩ := local_patch (ha z trivial)
    exact p.holomorphic hr

end PlasmaLean.Circular.CoilControl.Newton
