/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteMeasure
public import PlasmaLean.Design.CircularMovingGraphCutFluxTrace

/-! # Outward flux observed on the physical boundary -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Contract Set Filter Topology
open scoped NNReal ENNReal

open Fields Cuts Cuts.PhaseMoment
open scoped ContDiff RealInnerProductSpace

namespace Dilute

variable {k T : ℝ} {g : Space → ℝ} {D : Set Space}

theorem test_flux (p : 0 < k) (c : ContDiff ℝ ∞ g)
    (v : ℝ → Space → Space) (t : ℝ) :
    testFlux (g ∘ back k) (channel k k⁻¹ v) t = k * testFlux g v (t/k) := by
  let f : Space → ℝ := fun x => fderiv ℝ g x (v (t/k) x)
  have point (x : Space) :
      fderiv ℝ (g ∘ back k) x (channel k k⁻¹ v t x) = k⁻¹^2 * f (back k x) := by
    have h : fderiv ℝ (g ∘ back k) x = _ :=
      ((c.differentiable (by simp) (back k x)).hasFDerivAt.comp x
        ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul k⁻¹)).fderiv
    rw [h]
    simp [f,channel,sq,mul_assoc]
  rw [testFlux,testFlux]
  simp_rw [point]
  rw [integral_const_mul]
  change k⁻¹^2 * (∫ x, f (k⁻¹ • x)) = k * ∫ x, f x
  rw [Measure.integral_comp_inv_smul_of_nonneg volume f p.le,
    show Module.finrank ℝ Space = 3 from finrank_euclideanSpace_fin,smul_eq_mul]
  field_simp

theorem timed (p : 0 < k) (f : ℝ → ℝ) (a b : ℝ) :
    (∫ t in a..b, k * f (t/k)) = k^2 * ∫ t in a/k..b/k, f t := by
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_div f p.ne',
    smul_eq_mul,sq,mul_assoc]

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
