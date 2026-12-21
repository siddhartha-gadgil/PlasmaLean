/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCauchySlice

/-! # Column expansion of the projected Cauchy data -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Cauchy
open Fields

theorem column_sum (B : Space →L[ℝ] Space) (v : Vector3) :
    ∑ i : Fin 3, (v i).re • B (EuclideanSpace.single i 1) = B (project v) := by
  simp only [← map_smul,← map_sum]
  congr 1
  ext j
  change _ = (v j).re
  simp [Pi.single_apply]

end PlasmaLean.Circular.Construction.Flow.Cauchy
