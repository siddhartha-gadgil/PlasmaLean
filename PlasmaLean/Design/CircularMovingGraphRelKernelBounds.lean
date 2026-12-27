/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelKernelArithmetic

/-! # Sound integer upper and lower comparisons for the accepted reaction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Bosch (Ratio)

/-- Exact adjustment of the exponential factor for a flux multiplier in ten-thousandths. -/
def adjust (m : ℕ) (x : Ratio) : Ratio := x.times ⟨m,10000⟩

/-- Squared lower sample with the factor 0.9995. -/
def kernelLo (i b : ℕ) :=
  (base 52000 2005 (lo i) (hi i)).times ((adjust 9995 (Bosch.expLo b 1000000)).power 2)

/-- Squared upper sample with the factor 1.0005. -/
def kernelHi (i a : ℕ) :=
  (base 52002 2001 (hi i) (lo i)).times ((adjust 10005 (Bosch.expHi a 1000000)).power 2)

/-- Denominator needed for the rational lower comparison. -/
theorem kernelLo_pos {i b : ℕ} (d : 0 < den (hi i) (lo i)) :
    0 < (kernelLo i b).d := by
  have p : 0 < hi i := by unfold hi; positivity
  exact Nat.mul_pos (by unfold base scale; dsimp; positivity)
    (pow_pos (Nat.mul_pos (Bosch.expLo_pos (by norm_num)) (by norm_num)) _)

/-- Denominator needed for the rational upper comparison. -/
theorem kernelHi_pos {i a : ℕ} (g : i ∈ grid) (d : 0 < den (lo i) (hi i)) :
    0 < (kernelHi i a).d := by
  have q : 0 < i := lt_of_lt_of_le (by norm_num : 0 < 256) (Finset.mem_Ico.mp g).1
  have p : 0 < lo i := by unfold lo; positivity
  exact Nat.mul_pos (by unfold base scale; dsimp; positivity)
    (pow_pos (Nat.mul_pos (Bosch.expHi_pos (by norm_num)) (by norm_num)) _)

/-- Evaluate the flux adjustment in real units. -/
theorem adjust_val (m : ℕ) (x : Ratio) :
    (adjust m x).value = x.value * ((m:ℝ)/10000) := by
  rw [adjust,Ratio.times_val]
  norm_num [Ratio.value]

/-- Soundness of the lower square test before the plateau restriction. -/
theorem kernelLo_sound {i a b l : ℕ} (g : i ∈ grid) (d : 0 < den (hi i) (lo i))
    (e : expOk i a b = true)
    (v : (Ratio.power (Bosch.digit l) 2).le (kernelLo i b) = true) :
    Bosch.out l ≤ 0.9995*sample 52000 2005 (left i) (right i) := by
  obtain ⟨_,_,p,q,r,_⟩ := node_bounds g
  have j := q.trans r.le
  have s := sample_nonneg (u := 2005) (by norm_num : (0:ℝ) ≤ 52000)
    p (p.trans_le j) (by linarith only [j])
  apply Bosch.out_le v (kernelLo_pos d) (mul_nonneg (by norm_num) s)
  rw [kernelLo,Ratio.times_val,Ratio.power_val,adjust_val,base_val _ _ d,
    (endpoints i).1,(endpoints i).2,mul_pow (0.9995:ℝ),sample_sq _ _ (by norm_num) p.le]
  push_cast
  have n : 0 ≤ Bosch.prefK 52000 2005 (left i) (right i) := by
    unfold Bosch.prefK
    positivity
  have z := pow_le_pow_left₀ (Ratio.nonneg _) (exp_bounds g e).1 2
  linarith only [mul_le_mul_of_nonneg_left z n]

/-- Soundness of the upper square test before excluding inactive panels. -/
theorem kernelHi_sound {i a b u : ℕ} (g : i ∈ grid) (d : 0 < den (lo i) (hi i))
    (e : expOk i a b = true)
    (v : (kernelHi i a).le (Ratio.power (Bosch.digit u) 2) = true) :
    1.0005*sample 52002 2001 (right i) (left i) ≤ Bosch.out u := by
  obtain ⟨_,_,p,q,r,_⟩ := node_bounds g
  have j := p.trans_le (q.trans r.le)
  apply Bosch.le_out v (kernelHi_pos g d)
  rw [kernelHi,Ratio.times_val,Ratio.power_val,adjust_val,base_val _ _ d,
    (endpoints i).1,(endpoints i).2,mul_pow (1.0005:ℝ),sample_sq _ _ (by norm_num) j.le]
  push_cast
  have n : 0 ≤ Bosch.prefK 52002 2001 (right i) (left i) := by
    unfold Bosch.prefK
    positivity
  have z := pow_le_pow_left₀ (Real.exp_pos _).le (exp_bounds g e).2 2
  linarith only [mul_le_mul_of_nonneg_left z n]

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
