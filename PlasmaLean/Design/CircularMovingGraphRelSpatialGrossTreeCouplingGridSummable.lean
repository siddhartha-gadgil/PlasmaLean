/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridEstimate

/-! # Almost sure convergence by summable observation errors -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Interval

namespace Gross.Transition


variable {X : Type} [MeasurableSpace X] {μ : Measure X} {f : ℕ → X → ℝ}

/-- A summable sequence of nonnegative integrals has almost surely
summable pointwise terms. -/
theorem ae_summable (k : ∀ n, Integrable (f n) μ) (h : ∀ n x, 0 ≤ f n x)
    (v : Summable (fun n => ∫ x, f n x ∂μ)) :
    ∀ᵐ x ∂μ, Summable (fun n => f n x) := by
  let g : ℕ → X → ℝ≥0∞ := fun n x => ENNReal.ofReal (f n x)
  have m (n : ℕ) : AEMeasurable (g n) μ := (k n).aemeasurable.ennreal_ofReal
  have e (n : ℕ) : (∫⁻ x, g n x ∂μ) = ENNReal.ofReal (∫ x, f n x ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (k n) (ae_of_all _ (h n))).symm
  have u : (∫⁻ x, ∑' n, g n x ∂μ) ≠ ∞ := by
    rw [lintegral_tsum m]
    simp only [e]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (h n)) v]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum m) u] with x l
  simpa only [g,ENNReal.toReal_ofReal (h _ x)] using ENNReal.summable_toReal l.ne

/-- Geometric refinement makes a first-order integral bound summable. -/
theorem geometric_summable {r : ℕ → ℝ} {C : ℝ} (j : ∀ n, 0 ≤ r n)
    (h : ∀ n : ℕ, r n ≤ 1 / (n+1:ℝ) * C) : Summable (fun n => r (2^n)) := by
  have a := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right |C|
  refine Summable.of_nonneg_of_le (fun n => j _) (fun n => (h _).trans ?_) a
  simp only [one_div,inv_pow,Nat.cast_pow,Nat.cast_ofNat]
  apply le_trans (b:= ((2:ℝ)^n + 1)⁻¹ * |C|)
  · exact mul_le_mul_of_nonneg_left (le_abs_self C) (by positivity)
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ (by positivity) (le_add_of_nonneg_right zero_le_one)) (abs_nonneg _)

end Gross.Transition

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
