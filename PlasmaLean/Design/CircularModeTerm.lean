/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularModeMajor
public import PlasmaLean.Design.CircularModeWave

/-! # Bounds for the character series and its derivative -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

variable {a : Mode → ℂ} {A s σ : ℝ} {n : ℕ} {z : Angles}

def modeD (a : Mode → ℂ) (k : Mode) (z : Angles) :=
  (a k * wave k z) • phaseK k

theorem modeD_has (a : Mode → ℂ) (k : Mode) (z : Angles) :
    HasFDerivAt (fun x => a k * wave k x) (modeD a k z) z := by
  simpa [modeD,wave,smul_smul] using! (phaseK k).hasFDerivAt.cexp.const_mul (a k)

theorem Decay.term (h : Decay a A s n) (hz : z ∈ strip (s-σ)) (k : Mode) :
    ‖a k * wave k z‖ ≤ A*lengthK k^n * Real.exp (-(σ*lengthK k)) := by
  rw [norm_mul]
  refine (mul_le_mul (h k) (wave_bound hz k) (norm_nonneg _) ((norm_nonneg _).trans (h k))).trans ?_
  rw [mul_assoc (A * _),← Real.exp_add]
  apply le_of_eq
  ring_nf

theorem Decay.dterm (h : Decay a A s n) (ha : 0 ≤ A) (hs : 0 < σ)
    (hz : z ∈ strip (s-σ)) (k : Mode) : ‖modeD a k z‖ ≤ major A σ (n+1) k := by
  rw [modeD,norm_smul]
  refine (mul_le_mul (h.term hz k) (phaseK_bound k) (norm_nonneg _)
    ((norm_nonneg _).trans (h.term hz k))).trans ?_
  convert major_bound ha hs (n+1) k using 1
  ring

theorem dominated {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : Mode → E} (ha : 0 ≤ A) (hs : 0 < σ) (hu : σ ≤ 1)
    (bd : ∀ k, ‖f k‖ ≤ major A σ n k) :
    Summable f ∧ ‖∑' k, f k‖ ≤ 36*2^n*n.factorial*A/σ^(n+2) := by
  obtain ⟨sm,le⟩ := major_sum ha hs hu n
  have sn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) bd sm
  have sf := sn.of_norm
  exact ⟨sf,(norm_tsum_le_tsum_norm sn).trans ((sn.tsum_le_tsum bd sm).trans le)⟩

end PlasmaLean.Circular.CoilControl.Newton
