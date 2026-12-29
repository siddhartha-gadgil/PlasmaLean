/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptCovariance

/-! # Averaging the two-time kernel in the energy space -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open MaxwellGroup MaxwellGroup.Kirchhoff
open scoped RealInnerProductSpace ContDiff Interval

namespace Prompt

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
theorem covariance_int {V : Ω → State} (i : Integrable V μ) :
    Integrable (fun p : Ω × Ω => (inner ℂ (V p.1) (V p.2)).re) (μ.prod μ) := by
  have iv : Integrable (fun p : Ω × Ω => inner ℂ (V p.1) (V p.2)) (μ.prod μ) := by
    refine (i.norm.mul_prod i.norm).mono'
      (i.aestronglyMeasurable.comp_fst.inner i.aestronglyMeasurable.comp_snd) ?_
    exact Eventually.of_forall fun _ => norm_inner_le_norm _ _
  exact iv.re

omit [IsFiniteMeasure μ] in
theorem inner_mean {V : Ω → State} (i : Integrable V μ) (U : State) :
    (∫ x, (inner ℂ U (V x)).re ∂μ) = (inner ℂ U (∫ x, V x ∂μ)).re := by
  rw [← integral_inner i]
  exact Complex.reCLM.integral_comp_comm (i.const_inner (𝕜:=ℂ) U)

theorem mean_square {V : Ω → State} (i : Integrable V μ) :
    ‖∫ x, V x ∂μ‖ ^ 2 =
      ∫ z : Ω × Ω, (inner ℂ (V z.1) (V z.2)).re ∂μ.prod μ := by
  rw [integral_prod _ (covariance_int i)]
  simp only [inner_mean i]
  have e : ‖∫ x, V x ∂μ‖ ^ 2 = (inner ℂ (∫ x, V x ∂μ) (∫ x, V x ∂μ)).re := by
    rw [inner_self_eq_norm_sq_to_K]
    change _ = ((↑‖∫ x, V x ∂μ‖ : ℂ) ^ 2).re
    rw [← Complex.ofReal_pow,Complex.ofReal_re]
  rw [e,← inner_mean i]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact inner_re_symm (𝕜:=ℂ) _ _

theorem energy_error {V : Ω → State} (i : Integrable V μ)
    {f : Ω × Ω → ℝ} (j : Integrable f (μ.prod μ)) {C : ℝ}
    (h : ∀ᵐ z ∂μ.prod μ, |(inner ℂ (V z.1) (V z.2)).re - f z| ≤ C) :
    |‖∫ x, V x ∂μ‖ ^ 2 - ∫ z, f z ∂μ.prod μ| ≤ C * μ.real univ ^ 2 := by
  rw [mean_square i,← integral_sub (covariance_int i) j,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C:=C) ?_).trans_eq ?_
  · simpa only [Real.norm_eq_abs] using h
  rw [measureReal_def,measureReal_def,← univ_prod_univ,Measure.prod_prod,ENNReal.toReal_mul,sq]

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
