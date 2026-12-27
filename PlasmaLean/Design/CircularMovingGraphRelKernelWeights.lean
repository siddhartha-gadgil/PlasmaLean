/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelKernelPanel

/-! # Uniform gamma density bounds on the comparison grid -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Bosch (Ratio)

/-- Squared gamma-density prefactor. The temperature and π arguments are in
hundredths and ten-thousandths respectively. -/
def baseW (i t p : ℕ) : Ratio := ⟨4*i*100^3*10000,32*t^3*p⟩

/-- The same analytic prefactor as in the original Bosch comparison. -/
theorem baseW_val (i t p : ℕ) :
    (baseW i t p).value = Bosch.prefW (node i) (t/100) (p/10000) := by
  unfold baseW Ratio.value Bosch.prefW node
  push_cast
  ring

/-- Squared density lower bound, using the right endpoint in the exponential. -/
def weightLo (i : ℕ) : Ratio :=
  (baseW i 1501 31416).times ((Bosch.expLo (i+1) 480).power 2)

/-- Squared density upper bound, using the left endpoint in the exponential. -/
def weightHi (i : ℕ) : Ratio :=
  (baseW (i+1) 1500 31415).times ((Bosch.expHi (100*i) (32*1501)).power 2)

/-- Positive denominator for the lower weight. -/
theorem weightLo_pos (i : ℕ) : 0 < (weightLo i).d :=
  Nat.mul_pos (by norm_num [baseW]) (pow_pos (Bosch.expLo_pos (by norm_num)) _)

/-- Positive denominator for the upper weight. -/
theorem weightHi_pos (i : ℕ) : 0 < (weightHi i).d :=
  Nat.mul_pos (by norm_num [baseW]) (pow_pos (Bosch.expHi_pos (by norm_num)) _)

/-- Density of the Gaussian relative energy on the original panel, with no
widening. Only the reaction factors need the relativistic enlargement. -/
theorem weight_sq {i : ℕ} {E θ : ℝ} (g : i ∈ grid) (ht : θ ∈ Icc 15 15.01)
    (h : E ∈ Icc (node i) (right i)) :
    (gammaWeight (E/θ)/θ)^2 ∈ Icc (weightLo i).value (weightHi i).value := by
  have l : 15 ≤ θ := ht.1
  have u : θ ≤ 15.01 := ht.2
  have t : 0 < θ := by linarith
  have a : 0 ≤ node i := by unfold node; positivity
  have p := a.trans h.1
  have r := (Finset.mem_Ico.mp g).2
  have lk : 100*(i:ℝ)/48032 ≤ E/θ := by
    calc
      _ = node i/15.01 := by unfold node; ring
      _ ≤ _ := div_le_div₀ p h.1 t u
  have uk : E/θ ≤ ((i:ℝ)+1)/480 := by
    calc
      _ ≤ right i/15 := div_le_div₀ (p.trans h.2) h.2 (by norm_num) l
      _ = _ := by unfold right node; push_cast; ring
  have el := (Bosch.exp_interval (x := i+1) (y := 480) (by norm_num) (by omega)).1
  have eu := (Bosch.exp_interval (x := 100*i) (y := 32*1501) (by norm_num) (by omega)).2
  push_cast at el eu
  have lo' := el.trans (exp_le_exp.mpr (neg_le_neg uk))
  have hi' := (exp_le_exp.mpr (neg_le_neg lk)).trans eu
  rw [Bosch.weight_square p t,weightLo,weightHi,Ratio.times_val,Ratio.power_val,
    Ratio.times_val,Ratio.power_val]
  refine ⟨mul_le_mul ?_ (pow_le_pow_left₀ (Ratio.nonneg _) lo' _)
    (sq_nonneg _) (by unfold Bosch.prefW; positivity),
    mul_le_mul ?_ (pow_le_pow_left₀ (Real.exp_pos _).le hi' _)
      (sq_nonneg _) (Ratio.nonneg _)⟩
  · rw [baseW_val]
    exact Bosch.prefW_mono a h.1 t (by norm_num; linarith) Real.pi_pos
      (by norm_num; linarith [pi_lt_d4])
  · rw [baseW_val]
    exact Bosch.prefW_mono p h.2 (by norm_num) (by norm_num; linarith)
      (by norm_num) (by norm_num; linarith [pi_gt_d4])

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
