/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPowerSelection

/-! # Simultaneous linear scaling of the winding and pressure windows -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open Metric

namespace Setup
variable {q : Plan} {u : Setup q}

def LinearWindow (q : Plan) (δ : ℝ) :=
  0 < δ ∧ δ ≤ q.ρ/2 ∧ ∀ (a : ℝ), 0 < a → a ≤ 1 →
    ∀ t : ℂ, ‖t‖ < a*δ → 2*q.B/q.ρ*‖t‖ ≤ a*q.e/2

theorem linear_window (q : Plan) (pe : 0 < q.e) : ∃ δ, LinearWindow q δ := by
  obtain ⟨δ,pd,le,h⟩ := small_window q pe
  refine ⟨δ,pd,le,?_⟩
  intro a pa _ t ht
  have d : ‖t / (a:ℂ)‖ = ‖t‖ / a := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pa]
  have b := h _ (d.trans_lt ((div_lt_iff₀' pa).mpr ht))
  rw [d,← mul_div_assoc,div_le_iff₀ pa] at b
  linarith

variable {δ a ω : ℝ}

theorem LinearWindow.le (h : LinearWindow q δ) (ha : a ≤ 1) :
    a*δ ≤ q.ρ/2 :=
  (mul_le_of_le_one_left h.1.le ha).trans h.2.1

theorem LinearWindow.initial (h : LinearWindow q δ) (pa : 0 < a) (ha : a ≤ 1)
    (tube : u.Tube ω) (near : |ω-u.a| ≤ a*q.e/2) :
    ∀ t ∈ ball (0:ℂ) (a*δ), ∀ z ∈ strip q.s, u.defect ω u.seed t z ≤ a*q.e := by
  intro t ht z hz
  have mem : ‖t‖ < a*δ := by simpa using Metric.mem_ball.mp ht
  have bd := tube.initial_bound (mem.trans_le (h.le ha)) hz
  rw [abs_sub_comm] at near
  exact bd.trans (by linarith [h.2.2 a pa ha t mem])

end Setup

end PlasmaLean.Circular.CoilControl.Newton
