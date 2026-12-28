/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridProjected

/-! # Passing integrable projected observables under weak convergence -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Interval

namespace Gross.Transition

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    {J : Type} {U : Ultrafilter J} {A : Set X} {μ : J → FiniteMeasure X}
    {ν : FiniteMeasure X} {C : ℝ≥0}
variable {σ : Measure X} {ρ : Measure Y} {f : Y → ℝ} {q : X → Y}

omit [TopologicalSpace Y] [BorelSpace Y] in
/-- A fixed marginal and a bounded multiplier give a uniform error
estimate for approximating an integrable projected observable. -/
theorem projected_error (a : BoundedContinuousFunction X ℝ)
    (m : Measurable q) (h : σ.map q = ρ) (j : Integrable f ρ)
    {g : Y → ℝ} (k : Integrable g ρ) :
    dist (∫ x, a x * f (q x) ∂σ) (∫ x, a x * g (q x) ∂σ) ≤
      ‖a‖ * ∫ y, ‖f y - g y‖ ∂ρ := by
  subst ρ
  have b : ∀ᵐ x ∂σ, ‖a x‖ ≤ ‖a‖ := ae_of_all _ a.norm_coe_le_norm
  have c := a.continuous.aestronglyMeasurable (μ:=σ)
  have d := (j.sub k).norm
  have e : (∫ y, ‖f y - g y‖ ∂σ.map q) = ∫ x, ‖f (q x) - g (q x)‖ ∂σ :=
    integral_map m.aemeasurable d.aestronglyMeasurable
  have u : Integrable (fun x => a x * f (q x)) σ := (j.comp_measurable m).bdd_mul c b
  have v : Integrable (fun x => a x * g (q x)) σ := (k.comp_measurable m).bdd_mul c b
  rw [dist_eq_norm,← integral_sub u v,e,← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  refine integral_mono_ae (u.sub v).norm ((d.comp_measurable m).const_mul _) ?_
  filter_upwards with x
  simp only [← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_right (a.norm_coe_le_norm _) (norm_nonneg _)

end Gross.Transition

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
