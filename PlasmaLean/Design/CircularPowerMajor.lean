/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPowerWave

/-! # A common majorant for all homogeneous Fourier terms -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

def piece (a : Mode → ℂ) (z : Angles) (n : ℕ) (k : Mode) :=
  (a k * wave k z) • waveJet k n

def expansion (a : Mode → ℂ) (z : Angles) : FormalMultilinearSeries ℂ Angles ℂ :=
  fun n => ∑' k, piece a z n k

variable {a : Mode → ℂ} {A s σ : ℝ} {z : Angles}
    (d : Decay a A s 0) (ha : 0 ≤ A) (hs : 0 < σ) (hu : σ ≤ 1)
    (hz : z ∈ strip (s-σ))

namespace Decay
include d ha hs hz

theorem piece_le (n : ℕ) (k : Mode) :
    ‖piece a z n k‖ ≤ major A σ n k / (n.factorial:ℝ) := by
  have p : 0 ≤ lengthK k := add_nonneg (abs_nonneg _) (abs_nonneg _)
  rw [piece,norm_smul]
  refine (mul_le_mul (d.term hz k) (waveJet_norm k n) (norm_nonneg _) (by positivity)).trans ?_
  convert div_le_div_of_nonneg_right (major_bound ha hs n k)
    (Nat.cast_nonneg (α := ℝ) n.factorial) using 1
  ring

include hu

theorem pieces (n : ℕ) :
    Summable (piece a z n) ∧ ‖expansion a z n‖ ≤ 36*2^n*A/σ^(n+2) := by
  obtain ⟨su,bd⟩ := major_sum ha hs hu n
  have sn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (d.piece_le ha hs hz n) (su.div_const (n.factorial:ℝ))
  refine ⟨sn.of_norm,(norm_tsum_le_tsum_norm sn).trans
    ((sn.tsum_le_tsum (d.piece_le ha hs hz n) (su.div_const _)).trans ?_)⟩
  rw [tsum_div_const]
  refine (div_le_div_of_nonneg_right bd (by positivity)).trans (le_of_eq ?_)
  have np : 0 < (n.factorial:ℝ) := by positivity
  field_simp

end Decay

end PlasmaLean.Circular.CoilControl.Newton
