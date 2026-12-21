/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPowerMajor

/-! # Analyticity of the Fourier sum by absolute rearrangement -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

variable {a : Mode → ℂ} {A s σ : ℝ} {z : Angles}
    (d : Decay a A s 0) (ha : 0 ≤ A) (hs : 0 < σ) (hu : σ ≤ 1)
    (hz : z ∈ strip (s-σ))

namespace Decay
include d ha hs hu hz

theorem diagonal {y : Angles} (hy : ‖y‖ < σ/4) :
    HasSum (fun n => expansion a z n (fun _ => y)) (series a (z+y)) := by
  let f := fun n k => piece a z n k (fun _ => y)
  have geom := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have mg := (major_sum ha hs hu 0).1
  have big : Summable (fun p : ℕ × Mode => major A σ 0 p.2 * (1/2:ℝ)^p.1) := by
    apply (summable_prod_of_nonneg (f := fun p : ℕ × Mode => major A σ 0 p.2 * (1/2:ℝ)^p.1) (by intro p; dsimp [major]; positivity)).mpr
    refine ⟨fun n => mg.mul_right ((1/2:ℝ)^n),?_⟩
    simp only [tsum_mul_right]
    exact geom.mul_left _
  have su : Summable (Function.uncurry f) := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ big
    rintro ⟨n,k⟩
    refine ((piece a z n k).le_opNorm (fun _ => y)).trans ?_
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    refine (mul_le_mul (d.piece_le ha hs hz n k)
      (pow_le_pow_left₀ (norm_nonneg _) hy.le n) (by positivity)
      (by unfold major; positivity)).trans (le_of_eq ?_)
    simp [major]
    have np : 0 < (n.factorial:ℝ) := by positivity
    field_simp
    ring_nf
    rw [mul_assoc,← mul_pow]
    norm_num
  have row (n) : expansion a z n (fun _ => y) = ∑' k, f n k :=
    (ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => Angles) ℂ (fun _ => y)).map_tsum
      (d.pieces ha hs hu hz n).1
  simp only [row]
  have col (k) : ∑' n, f n k = a k * wave k (z+y) := by
    simpa [f,piece,wave,map_add,Complex.exp_add,mul_assoc] using
      ((waveJet_sum k y).mul_left (a k * wave k z)).tsum_eq
  rw [series,← show (∑' k, ∑' n, f n k) = _ from tsum_congr col,su.tsum_comm]
  exact su.prod.hasSum

end Decay

end PlasmaLean.Circular.CoilControl.Newton
