/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTubeApproximation
public import PlasmaLean.Design.CircularHighDecay

/-! # Fourier moments and the real truncation error -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

def mesh (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity

theorem mesh_zero : Tendsto mesh atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall mesh_pos⟩

def weight (k : ℕ) (a : ℕ → ℂ) (i : ℕ) := ((i:ℝ)+1)^k*‖a (i+1)‖

def Moment (k : ℕ) (a : ℕ → ℂ) := Summable (weight k a)

variable {a : ℕ → ℂ} {k : ℕ}

theorem Moment.down (h : Moment k a) {l : ℕ} (le : l ≤ k) : Moment l a := by
  apply Summable.of_nonneg_of_le _ _ h
  · intro i; unfold weight; positivity
  · intro i
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp) le) (norm_nonneg _)

theorem Moment.waves (h : Moment k a) : SummableWaves a := by
  simpa [Moment,show weight 0 a = fun i => ‖a (i+1)‖ by ext; simp [weight],SummableWaves] using h.down (Nat.zero_le k)

theorem moment_tail (h : Moment 12 a) (n : ℕ) (t : ℝ) :
    ‖(∑ i ∈ Finset.range n, (a (i+1)*CircleEquation.wave (i+1) t).re) -
      CircleEquation.series a t‖ ≤ (∑' i, weight 12 a i) * mesh n ^ 12 := by
  let f := fun i : ℕ => (a (i+1)*CircleEquation.wave (i+1) t).re
  have sf : Summable f := h.waves.eval t
  change ‖(∑ i ∈ Finset.range n, f i) - ∑' i, f i‖ ≤ _
  rw [← sf.sum_add_tsum_nat_add n,sub_add_cancel_left,norm_neg,← tsum_mul_right]
  have ss := sf.norm.comp_injective (show Function.Injective (fun i : ℕ => i+n) by
    intro x y he; exact Nat.add_right_cancel he)
  refine (norm_tsum_le_tsum_norm ss).trans ?_
  apply Summable.tsum_le_tsum_of_inj (fun i => i+n) (fun _ _ eq => Nat.add_right_cancel eq)
    _ _ ss (h.mul_right _)
  · intro i _
    unfold weight mesh
    positivity
  · intro i
    unfold f weight mesh
    rw [Function.comp_apply,Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul,wave_norm,mul_one,div_pow,one_pow,← div_eq_mul_one_div,le_div_iff₀ (by positivity),
      mul_comm ‖_‖]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) i]) _) (norm_nonneg _)

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
