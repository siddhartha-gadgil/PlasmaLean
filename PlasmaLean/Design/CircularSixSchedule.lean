/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSixStep

/-! # Geometric errors for the exponent-six correction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries

open Filter Topology

def sixError (e : ℝ) (n : ℕ) := e / (2:ℝ)^(34*n)

theorem sixError_geom (e : ℝ) (n : ℕ) : sixError e n = e*((1/2:ℝ)^34)^n := by
  rw [sixError,pow_mul,div_pow,div_pow,one_pow,one_pow,mul_one_div]

theorem sixError_tendsto (e : ℝ) : Tendsto (sixError e) atTop (𝓝 0) := by
  rw [funext (sixError_geom e)]
  simpa only [mul_zero] using! (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ (1/2)^34) (by norm_num)).const_mul e

theorem six_schedule {A e σ : ℝ} (pe : 0 ≤ e) (p : 0 < σ)
    (small : A*e ≤ (budget σ)^8/2^34) (n : ℕ) :
    A*(sixError e n)^2 / (budget (cut σ n))^8 ≤ sixError e (n+1) := by
  have pos : 0 < budget (cut σ n) := by unfold budget cut; positivity
  have rate : ((1/2:ℝ)^34)^n ≤ ((1/2:ℝ)^n)^32 := by
    rw [← pow_mul,← pow_mul,Nat.mul_comm n]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.mul_le_mul_right n (by decide))
  rw [div_le_iff₀ (pow_pos pos _),sixError_geom,sixError_geom,pow_succ]
  calc
    _ = (A*e) * ((1/2:ℝ)^34)^n * (e*((1/2:ℝ)^34)^n) := by ring
    _ ≤ (budget σ ^ 8 / 2^34) * ((1/2:ℝ)^n)^32 * (e*((1/2:ℝ)^34)^n) :=
      mul_le_mul_of_nonneg_right (mul_le_mul small rate (by positivity) (by positivity))
        (by positivity)
    _ = _ := by unfold budget cut; ring

end PlasmaLean.Circular.Construction.Flow.RotationSeries
