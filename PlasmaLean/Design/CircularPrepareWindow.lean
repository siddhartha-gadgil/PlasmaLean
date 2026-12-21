/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPrepareField
public import PlasmaLean.Design.CircularPrepareLabel
public import PlasmaLean.Design.CircularPrepareHol

/-! # Substitution of the current labels into analytic state functions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open Metric JetData
namespace Setup
variable {q : Plan} {u : Setup q} {ω : ℝ} {n : ℕ} {g : Lift}

structure Window (u : Setup q) (ω : ℝ) (n : ℕ) (g : Lift) : Prop where
  data : u.Tube ω
  smooth : OnDisc g q.ρ (q.run.width n)
  near : ∀ t ∈ ball (0:ℂ) q.ρ, ∀ z ∈ strip (q.run.width n),
      dist ((g t).state z) ((u.seed t).state z) ≤ q.r/2
  err : ∀ t ∈ ball (0:ℂ) q.ρ, ∀ z ∈ strip (q.run.width n),
      u.defect ω g t z ≤ q.run.budget.e n

namespace Window
variable (h : u.Window ω n g) {t : ℂ} {z : Angles}
include h

theorem mem (ht : t ∈ ball (0:ℂ) q.ρ) (hz : z ∈ strip (q.run.width n)) :
    u.tube t z ((g t).state z) :=
  ⟨ht,smaller (q.width_le n) hz,h.near t ht z hz⟩

theorem angular {F : Field} (f : u.AnalyticField F) (ht : t ∈ ball (0:ℂ) q.ρ)
    (hz : z ∈ strip (q.run.width n)) :
    DifferentiableAt ℂ (fun y => F t y ((g t).state y)) z := by
  have sm := h.smooth.smooth _ ht
  have dx := ((sm.x z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have dw := ((sm.w z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have ds : DifferentiableAt ℂ (g t).state z :=
    ((sm.x z hz).differentiableAt (by norm_num)).prodMk
      ((dx.clm_apply (differentiableAt_const _)).prodMk
        ((dx.clm_apply (differentiableAt_const _)).prodMk
          ((dw.clm_apply (differentiableAt_const _)).prodMk
            (dw.clm_apply (differentiableAt_const _)))))
  exact (f.hol _ _ _ (h.mem ht hz)).comp (f := fun y => (t,y,(g t).state y)) z
    ((differentiableAt_const t).prodMk (differentiableAt_id.prodMk ds))

theorem pressure {F : Field} (f : u.AnalyticField F) (hz : z ∈ strip (q.run.width n)) :
    DifferentiableOn ℂ (fun t => F t z ((g t).state z)) (ball 0 q.ρ) := by
  intro t ht
  exact (f.hol _ _ _ (h.mem ht hz)).comp_differentiableWithinAt (f := fun y => (y,z,(g y).state z)) t
    (differentiableWithinAt_id.prodMk ((differentiableWithinAt_const z).prodMk
      (h.smooth.values z hz t ht)))

end Window
end Setup

end PlasmaLean.Circular.CoilControl.Newton
