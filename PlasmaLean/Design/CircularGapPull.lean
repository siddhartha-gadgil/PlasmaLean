/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Hausdorff

/-! # Pulling back excluded winding intervals through the root graph -/

@[expose] public section
namespace PlasmaLean.Circular.CoilControl
open MeasureTheory MeasureTheory.Measure

theorem pull_bound {g : ℝ → ℝ} (hg : AntilipschitzWith 2 g) (s : Set ℝ) :
    volume (g ⁻¹' s) ≤ 2 * volume s := by
  simpa [hausdorffMeasure_real] using hg.hausdorffMeasure_preimage_le (d := 1) zero_le_one s

end PlasmaLean.Circular.CoilControl
