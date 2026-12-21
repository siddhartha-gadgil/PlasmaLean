/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSmoothVertical

/-! # Uniform approximation on shrinking strips from finite Fourier moments -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

variable {a : ℕ → ℂ}

theorem partial_real (a : ℕ → ℂ) (n : ℕ) (t : ℝ) :
    partialWave a n t =
      ((∑ i ∈ Finset.range n, (a (i+1)*CircleEquation.wave (i+1) t).re : ℝ) : ℂ) := by
  simp [partialWave,harmonicTerm_real]

theorem partial_error (h : Moment 12 a) (n : ℕ) (t : ℝ) :
    ‖partialWave a n t - (CircleEquation.series a t : ℂ)‖ ≤
      (∑' i, weight 12 a i) * mesh n ^ 12 := by
  rw [partial_real,← Complex.ofReal_sub,Complex.norm_real]
  exact moment_tail h n t

theorem partial_close (h : Moment 12 a) {δ : ℝ} (pd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ z : ℂ, |z.im| < 32*mesh n →
      ‖partialWave a n z - (CircleEquation.series a z.re : ℂ)‖ ≤ δ := by
  have m := tendsto_nhdsWithin_iff.mp mesh_zero |>.1
  have lim : Tendsto (fun n => waveBound (raised a) * (32*mesh n) +
      (∑' i, weight 12 a i)*mesh n^12) atTop (𝓝 0) := by
    simpa using ((m.const_mul (32:ℝ)).const_mul (waveBound (raised a))).add
      ((m.pow 12).const_mul (∑' i, weight 12 a i))
  filter_upwards [lim.eventually (gt_mem_nhds pd)] with n hn
  intro z hz
  exact (norm_sub_le_norm_sub_add_norm_sub _ (partialWave a n z.re) _).trans
    ((add_le_add (partial_vertical (h.down (by norm_num)) n z hz.le)
      (partial_error h n z.re)).trans (le_of_lt hn))

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
