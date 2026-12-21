/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCircleReduction

/-! # Slope bounds for the angular lift -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.CircleEquation

theorem slope_bounds {H : ℝ → ℝ} (h : ContDiff ℝ 17 H)
    (b : ∀ x y, |(H x - x) - (H y - y)| ≤ |x-y|/2) (x : ℝ) :
    deriv H x ∈ Set.Icc (1/2:ℝ) (3/2) := by
  have lip : LipschitzWith (1/2) (fun t => H t - t) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro u v
    rw [Real.dist_eq,Real.dist_eq]
    simpa [one_div,inv_mul_eq_div] using b u v
  have d := norm_deriv_le_of_lipschitz (x₀ := x) lip
  have e := ((h.differentiable (by norm_num) x).hasDerivAt.fun_sub (hasDerivAt_id' x)).deriv
  rw [e,Real.norm_eq_abs] at d
  norm_num at d
  constructor <;> linarith [abs_le.mp d]

theorem positive_lift {H : ℝ → ℝ} (h : ContDiff ℝ 17 H)
    (b : ∀ x y, |(H x - x) - (H y - y)| ≤ |x-y|/2) : StrictMono H :=
  strictMono_of_deriv_pos fun x => lt_of_lt_of_le (by norm_num) (slope_bounds h b x).1

end PlasmaLean.Circular.Construction.Flow.CircleEquation
