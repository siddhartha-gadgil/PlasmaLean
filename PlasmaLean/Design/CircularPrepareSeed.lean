/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPrepareData

/-! # Pressure and winding perturbations of the balanced seed -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open Metric JetData
namespace Setup
variable {q : Plan} {u : Setup q} {ω : ℝ} {n : ℕ} {g : Lift}

theorem seed_mem {t : ℂ} (ht : t ∈ ball (0:ℂ) q.ρ) {z : Angles} (hz : z ∈ strip q.s) :
    u.tube t z ((u.seed t).state z) :=
  ⟨ht,hz,by rw [dist_self]; exact (half_pos q.hr).le⟩

theorem AnalyticField.seed {F : Field} (h : u.AnalyticField F)
    {z : Angles} (hz : z ∈ strip q.s) :
    DifferentiableOn ℂ (fun t => F t z ((u.seed t).state z)) (ball 0 q.ρ) := by
  intro t ht
  exact (h.hol _ _ _ (seed_mem ht hz)).comp_differentiableWithinAt
    (f := fun y => (y,z,(u.seed y).state z)) t
    (differentiableWithinAt_id.prodMk ((differentiableWithinAt_const z).prodMk
      (u.start.values z hz t ht)))

theorem seed_error (u : Setup q) (ω : ℝ) {z : Angles} (hz : z ∈ strip q.s) :
    u.evalE 0 z ((u.seed 0).state z) = 0 ∧
      u.evalR ω 0 z ((u.seed 0).state z) = ((u.a-ω : ℝ) : ℂ) := by
  have h := (u.balanced z hz).le
  simp only [errorSize,max_le_iff,norm_le_zero_iff] at h
  refine ⟨h.1,?_⟩
  have a := h.2.1
  unfold evalR winding
  unfold winding at a
  rw [u.J 0 (mem_ball_self q.disc) z hz] at a ⊢
  rw [Complex.ofReal_sub]
  linear_combination a

end Setup

end PlasmaLean.Circular.CoilControl.Newton
