/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularFrameReference

/-! # Geometric strip widths and error budgets for the iteration -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open Filter Topology

def cut (σ : ℝ) (n : ℕ) := σ*(1/2:ℝ)^n

def targetError (e : ℝ) (n : ℕ) := e*(1/1024:ℝ)^n

variable {σ e : ℝ}

theorem cut_pos (p : 0 < σ) (n : ℕ) : 0 < cut σ n := by unfold cut; positivity

theorem cut_le (p : 0 < σ) (n : ℕ) : cut σ n ≤ σ :=
  mul_le_of_le_one_right p.le (pow_le_one₀ (by norm_num) (by norm_num))

theorem cut_succ (σ : ℝ) (n : ℕ) : cut σ (n+1) = cut σ n/2 := by
  unfold cut
  rw [pow_succ]
  ring

theorem target_nonneg (pe : 0 ≤ e) (n : ℕ) : 0 ≤ targetError e n := by
  unfold targetError
  positivity

theorem target_zero (e : ℝ) : Tendsto (targetError e) atTop (𝓝 0) := by
  simpa only [mul_zero] using! (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/1024) (by norm_num)).const_mul e

private theorem rate (n j : ℕ) (hj : j ≤ 10) :
    (1/1024:ℝ)^n ≤ ((1/2:ℝ)^n)^j := by
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by
    convert pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hj using 1
    norm_num) n

theorem schedule_error {M K N J e σ : ℝ} (p : 0 < σ) (pe : 0 ≤ e)
    (tiny : nextCost M K N J * e ≤ σ^8/1024) (n : ℕ) :
    nextError M K N J (targetError e n) (cut σ n) ≤ targetError e (n+1) := by
  rw [nextError,div_le_iff₀ (pow_pos (cut_pos p n) _)]
  unfold targetError cut
  rw [pow_succ]
  calc
    _ = (nextCost M K N J * e) * (1/1024:ℝ)^n * (e * (1/1024:ℝ)^n) := by ring
    _ ≤ (σ^8/1024) * ((1/2:ℝ)^n)^8 * (e * (1/1024:ℝ)^n) :=
      mul_le_mul_of_nonneg_right (mul_le_mul tiny (rate n 8 (by decide)) (by positivity)
        (by positivity)) (by positivity)
    _ = _ := by ring

theorem schedule_radius {M K e σ a : ℝ} (p : 0 < σ) (pa : 0 ≤ a)
    (tiny : radiusCost M K * e ≤ a*σ^5/2) (n : ℕ) :
    stepRadius M K (targetError e n) (cut σ n) / cut σ n ≤ cut a n/2 := by
  rw [stepRadius,div_le_iff₀ (cut_pos p n),div_le_iff₀ (pow_pos (cut_pos p n) _)]
  unfold targetError cut
  rw [← mul_assoc]
  refine (mul_le_mul tiny (rate n 6 (by decide)) (by positivity) (by positivity)).trans
    (le_of_eq ?_)
  ring

end PlasmaLean.Circular.Construction.Flow.RotationSeries
