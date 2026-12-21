/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularLiftPlan

/-! # A fixed neighborhood of the initial graph -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open Metric JetData

structure Setup (q : Plan) where
  a : ℝ
  H : ℂ → Angles → Angles → ℂ
  V : ℂ → Angles → Angles → ℂ
  seed : Lift
  start : OnDisc seed q.ρ q.s
  J : ∀ t ∈ ball (0:ℂ) q.ρ, ∀ z ∈ strip q.s, ((seed t).state z).2.2.1 = 1
  balanced : ∀ z ∈ strip q.s, errorSize a (H 0 z) (V 0 z) ((seed 0).state z) = 0

namespace Setup
variable {q : Plan} (u : Setup q)

def defect (ω : ℝ) (g : Lift) (t : ℂ) (z : Angles) :=
  errorSize ω (u.H t z) (u.V t z) ((g t).state z)

def Initial (ω : ℝ) :=
  ∀ t ∈ ball (0:ℂ) q.ρ, ∀ z ∈ strip q.s, u.defect ω u.seed t z ≤ q.e

structure Stage (ω : ℝ) (n : ℕ) (g : Lift) : Prop where
  smooth : OnDisc g q.ρ (q.run.width n)
  near : ∀ t ∈ ball (0:ℂ) q.ρ, ∀ z ∈ strip (q.run.width n),
    dist ((g t).state z) ((u.seed t).state z) ≤ q.spent n
  error : ∀ t ∈ ball (0:ℂ) q.ρ, ∀ z ∈ strip (q.run.width n),
    u.defect ω g t z ≤ q.run.budget.e n
  fixed : ω = u.a → g 0 = u.seed 0

theorem initial {ω : ℝ} (h : u.Initial ω) : u.Stage ω 0 u.seed := by
  constructor
  · rw [q.run.init]; exact u.start
  · simp [Plan.spent]
  · rw [q.run.init,q.run.initial]; exact h
  · exact fun _ => rfl

variable {u} {ω : ℝ} {n : ℕ} {g : Lift}

theorem Stage.jacobian (h : u.Stage ω n g) {t : ℂ} (ht : t ∈ ball (0:ℂ) q.ρ)
    {z : Angles} (hz : z ∈ strip (q.run.width n)) :
    ‖((g t).state z).2.2.1 - 1‖ ≤ 1/4 := by
  have bd := (h.near t ht z hz).trans (q.spent_le n)
  have j := u.J t ht z (smaller (q.width_le n) hz)
  simp only [dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,max_le_iff,j] at bd
  exact bd.2.2.1.trans (by linarith [q.cap])

end Setup

end PlasmaLean.Circular.CoilControl.Newton
