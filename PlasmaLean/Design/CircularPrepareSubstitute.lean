/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPrepareWindow
public import PlasmaLean.Design.CircularPrepareResidual

/-! # Periodicity and real values after substitution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open Metric JetData
namespace Setup
variable {q : Plan} {u : Setup q} {ω : ℝ} {n : ℕ} {g : Lift}

namespace Window
variable (h : u.Window ω n g) {t : ℂ} {z : Angles}
include h

theorem stripField {F : Field} {A : ℝ} (f : u.AnalyticField F)
    (ht : t ∈ ball (0:ℂ) q.ρ)
    (bd : ∀ y ∈ strip (q.run.width n), ‖F t y ((g t).state y)‖ ≤ A) :
    StripFunction (q.run.width n) A (fun y => F t y ((g t).state y)) := by
  have per := (h.smooth.smooth t ht).periods
  refine ⟨fun _ hz => h.angular f ht hz,bd,?_,?_⟩
  · intro a b
    rw [(per a b).1]
    exact f.xa t a b _
  · intro a b
    rw [(per a b).2]
    exact f.xu t a b _

theorem traceField {F : Field} (f : u.AnalyticField F)
    (ht : t ∈ ball (0:ℂ) q.ρ) (rt : t.im = 0) :
    RealTrace (fun y => F t y ((g t).state y)) := by
  have ps : 0 < q.run.width n := by linarith [q.run.room n,q.run.pos n]
  intro x y
  exact f.real t x y _ (h.mem ht (by simp [strip,ps])) rt
    (Labels.derivatives_real ps (h.smooth.smooth t ht) (h.smooth.real t ht rt) (x,y))

theorem jac (ht : t ∈ ball (0:ℂ) q.ρ) : StripFunction (q.run.width n) q.L (g t).jac :=
  (h.smooth.smooth t ht).jac_strip fun _ hz => (h.data.bounds _ _ _ (h.mem ht hz)).1

theorem nz (ht : t ∈ ball (0:ℂ) q.ρ) (hz : z ∈ strip (q.run.width n)) :
    (g t).jac z ≠ 0 := tube_ne (h.mem ht hz)

theorem mom (ht : t ∈ ball (0:ℂ) q.ρ) : StripFunction (q.run.width n) q.L (g t).mom :=
  (h.smooth.smooth t ht).mom_strip (fun _ hz => h.nz ht hz)
    fun _ hz => (h.data.bounds _ _ _ (h.mem ht hz)).2.1

end Window
end Setup

end PlasmaLean.Circular.CoilControl.Newton
