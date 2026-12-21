/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPrepareSeed
public import PlasmaLean.Design.CircularPrepareSmall
public import PlasmaLean.Design.CircularPrepareRadius

/-! # Initial smallness by shrinking the pressure and winding intervals -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open Metric JetData
namespace Setup
variable {q : Plan} {u : Setup q} {ω : ℝ} {n : ℕ} {g : Lift}

theorem Tube.initial_bound (h : u.Tube ω) {t : ℂ} (ht : ‖t‖ < q.ρ/2)
    {z : Angles} (hz : z ∈ strip q.s) :
    u.defect ω u.seed t z ≤ 2*q.B/q.ρ * ‖t‖ + |u.a-ω| := by
  have bd (y) (hy : y ∈ ball (0:ℂ) q.ρ) := h.localBound y _ _ (seed_mem hy hz)
  have E := small_disc (B := q.B) q.disc (h.energy_field.seed hz)
    (fun y hy => (bd y hy).1.bound _ (mem_ball_self q.hr)) ht
  have R := small_disc (B := q.B) q.disc (h.winding_field.seed hz)
    (fun y hy => (bd y hy).2.bound _ (mem_ball_self q.hr)) ht
  obtain ⟨e,r⟩ := u.seed_error ω hz
  rw [e,sub_zero] at E
  rw [r] at R
  have b := (norm_le_norm_sub_add _ _).trans (add_le_add_left R ‖((u.a-ω:ℝ):ℂ)‖)
  rw [Complex.norm_real,Real.norm_eq_abs] at b
  have mem : t ∈ ball (0:ℂ) q.ρ := by
    rw [mem_ball,dist_zero_right]
    exact ht.trans (half_lt_self q.disc)
  unfold defect errorSize
  rw [u.J t mem z hz,div_one,max_self]
  exact max_le (E.trans (le_add_of_nonneg_right (abs_nonneg _))) b

theorem small_window (q : Plan) (pe : 0 < q.e) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ q.ρ/2 ∧ ∀ t : ℂ, ‖t‖ < δ → 2*q.B/q.ρ*‖t‖ ≤ q.e/2 := by
  let k := |2*q.B/q.ρ|+1
  have pk : 0 < k := by unfold k; positivity
  refine ⟨min (q.ρ/2) (q.e/2/k),lt_min (half_pos q.disc) (div_pos (half_pos pe) pk),
    min_le_left _ _,?_⟩
  intro t ht
  have a : 2*q.B/q.ρ ≤ k := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  exact (mul_le_mul_of_nonneg_right a (norm_nonneg _)).trans
    ((le_div_iff₀' pk).mp (ht.le.trans (min_le_right _ _)))

end Setup

end PlasmaLean.Circular.CoilControl.Newton
