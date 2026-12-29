/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedBounds
public import PlasmaLean.Design.CircularMovingGraphRelMatchedStress

/-! # A uniform radius of admissible anisotropic stresses -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched


namespace Moments

variable (k : Moments) {P R η : ℝ} {S : Space →ₗ[ℝ] Space}

theorem positive_pressure (p : 0 ≤ P) (e : η ≤ 1/2)
    (b : ∀ X, |⟪S X,X⟫| ≤ η * P * ‖X‖^2) :
    P/2 ≤ P + thirdTrace S := by
  linarith [(abs_le.mp (trace_bound b)).1,mul_le_mul_of_nonneg_right e p]

theorem small_of_relative (p : 0 ≤ P) (e : η ≤ 1/2)
    (s : 16*k.total*R^2*η ≤ k.Q)
    (b : ∀ X, |⟪S X,X⟫| ≤ η * P * ‖X‖^2) :
    k.Small weights (axes S) (P + thirdTrace S) R := by
  intro u h
  have i := trace_bound b
  have z := (abs_nonneg _).trans i
  have t := k.total_pos
  have x : |tensor weights (axes S) u| ≤ 2*(η*P)*R^2 := by
    rw [deviator]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (sq_nonneg ‖u‖)]
    have a := pow_le_pow_left₀ (norm_nonneg u) h 2
    linarith [b u,mul_le_mul_of_nonneg_left a z,
      mul_le_mul_of_nonneg_right i (sq_nonneg ‖u‖)]
  linarith [mul_le_mul_of_nonneg_left x (show 0 ≤ k.total from t.le),
    mul_le_mul_of_nonneg_right s p,
    mul_le_mul_of_nonneg_right (positive_pressure p e b) k.quad.le]

theorem allows_of_relative (p : 0 ≤ P) (e : η ≤ 1/2)
    {q l : ℝ} {J : Space} (hq : 0 < q)
    (s : 8*R*(2*k.AE+k.AD)*k.total*(l*‖J‖) ≤ P*q*k.determinant)
    (b : ∀ X, |⟪S X,X⟫| ≤ η * P * ‖X‖^2) :
    k.Allows q l (P + thirdTrace S) R J := by
  unfold Allows
  linarith [mul_le_mul_of_nonneg_right (positive_pressure p e b)
    (mul_pos hq k.invertible).le]

theorem stress_prescribed {l : ℝ} (hl : 0 < l) (X : Space) :
    l^2 * (k.count l (P + thirdTrace S) * k.total * ‖X‖^2 +
      k.Q * tensor (k.adjust weights l) (axes S) X) = P*‖X‖^2 + ⟪S X,X⟫ := by
  rw [stress k _ _ hl,deviator]
  ring

end Moments

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
