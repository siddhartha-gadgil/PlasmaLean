/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSlitSelection

/-! # Local complex extensions centred at real angles -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open Metric

structure Patch (h : Label) (x : ℝ × ℝ) (r : ℝ) (F : Angular) : Prop where
  hol : ∀ z ∈ ball (embedPoint x) r, DifferentiableAt ℂ F z
  eq : ∀ y, embedPoint y ∈ ball (embedPoint x) r → F (embedPoint y) = (h y : ℂ)

def Continues (h : Label) (z : Angles) (c : ℂ) :=
  ∃ x r F, Patch h x r F ∧ z ∈ ball (embedPoint x) r ∧ F z = c

def complexify (h : Label) (z : Angles) : ℂ := by
  classical
  exact if a : ∃ c, Continues h z c then a.choose else 0

theorem embed_add (x y : ℝ × ℝ) : embedPoint (x+y) = embedPoint x + embedPoint y := by
  ext <;> simp [embedPoint]

theorem embed_sub (x y : ℝ × ℝ) : embedPoint (x-y) = embedPoint x - embedPoint y := by
  ext <;> simp [embedPoint]

theorem embed_dist (x y : ℝ × ℝ) : dist (embedPoint x) (embedPoint y) = dist x y := by
  rw [Prod.dist_eq,Prod.dist_eq]
  simp [embedPoint,dist_eq_norm,← Complex.ofReal_sub]

theorem Continues.shift {h : Label} {z : Angles} {c : ℂ} {a : ℝ × ℝ}
    (per : ∀ x, h (x+a) = h x) (p : Continues h z c) :
    Continues h (z+embedPoint a) c := by
  obtain ⟨x,r,F,g,hz,rfl⟩ := p
  refine ⟨x+a,r,fun w => F (w-embedPoint a),⟨?_,?_⟩,?_,by simp⟩
  · intro w hw
    have mem : w-embedPoint a ∈ ball (embedPoint x) r := by
      simpa [mem_ball,embed_add,dist_sub_left] using hw
    exact (g.hol _ mem).comp w (f := fun w => w-embedPoint a) (by fun_prop)
  · intro y hy
    rw [← embed_sub,g.eq]
    · simp [← per (y-a)]
    · simpa [mem_ball,embed_sub,embed_add,dist_sub_left] using hy
  · simpa [mem_ball,embed_add] using hz

end PlasmaLean.Circular.CoilControl.Newton
