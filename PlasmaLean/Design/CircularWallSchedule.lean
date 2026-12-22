/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallCanonicalStep

/-! # Error and motion schedules for canonical return maps -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries

open Filter Topology

def wallErr (e : ℝ) (n : ℕ) := e / (2:ℝ)^(44*n)

theorem wallErr_geom (e : ℝ) (n : ℕ) : wallErr e n = e*((1/2:ℝ)^44)^n := by
  rw [wallErr,pow_mul,div_pow,div_pow,one_pow,one_pow,mul_one_div]

theorem wallErr_tendsto (e : ℝ) : Tendsto (wallErr e) atTop (𝓝 0) := by
  rw [funext (wallErr_geom e)]
  simpa only [mul_zero] using! (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ (1/2)^44) (by norm_num)).const_mul e

private theorem wall_rate {m : ℕ} (hm : m ≤ 44) (n : ℕ) :
    ((1/2:ℝ)^44)^n ≤ ((1/2:ℝ)^n)^m := by
  rw [← pow_mul,← pow_mul,Nat.mul_comm n]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul_right n hm)

theorem wall_schedule {A e σ : ℝ} (pe : 0 ≤ e) (p : 0 < σ)
    (small : A*e ≤ σ^42/2^44) (n : ℕ) :
    A*(wallErr e n)^2 / (cut σ n)^42 ≤ wallErr e (n+1) := by
  rw [div_le_iff₀ (pow_pos (cut_pos p n) _),wallErr_geom,wallErr_geom,pow_succ]
  calc
    _ = (A*e) * ((1/2:ℝ)^44)^n * (e*((1/2:ℝ)^44)^n) := by ring
    _ ≤ (σ^42 / 2^44) * ((1/2:ℝ)^n)^42 * (e*((1/2:ℝ)^44)^n) :=
      mul_le_mul_of_nonneg_right (mul_le_mul small (wall_rate (by decide) n)
        (by positivity) (by positivity)) (by positivity)
    _ = _ := by unfold cut; ring

theorem wall_motion {A e σ a : ℝ} (_pe : 0 ≤ e) (p : 0 < σ) (pa : 0 < a)
    (small : A*e ≤ a*σ^22/2) (n : ℕ) :
    A*wallErr e n/(cut σ n)^22 ≤ cut a n/2 := by
  rw [div_le_iff₀ (pow_pos (cut_pos p n) _),wallErr_geom,← mul_assoc]
  refine (mul_le_mul small (wall_rate (m := 23) (by decide) n)
    (by positivity) (by positivity)).trans (le_of_eq ?_)
  unfold cut
  ring

end PlasmaLean.Circular.Construction.Flow.RotationSeries
