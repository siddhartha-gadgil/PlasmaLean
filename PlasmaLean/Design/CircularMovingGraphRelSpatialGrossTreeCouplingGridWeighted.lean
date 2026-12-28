/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridApprox

/-! # Weak convergence against a measured, possibly discontinuous generator -/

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
variable {ρ : Measure Y} {f : Y → ℝ} {q : X → Y}

/-- Weak convergence with an eventually prescribed second marginal
tests every integrable function on that marginal, multiplied by an
arbitrary bounded continuous function of the whole record. -/
theorem weak_projected [NormalSpace Y] [ρ.WeaklyRegular] (a : BoundedContinuousFunction X ℝ)
    (c : Continuous q) (j : Integrable f ρ)
    (h : ∀ᶠ b in (U : Filter J), (μ b : Measure X).map q = ρ)
    (k : (ν : Measure X).map q = ρ) (l : Tendsto μ (U : Filter J) (𝓝 ν)) :
    Tendsto (fun b => ∫ x, a x * f (q x) ∂(μ b : Measure X)) (U : Filter J)
      (𝓝 (∫ x, a x * f (q x) ∂(ν : Measure X))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨g,d,i⟩ := j.exists_boundedContinuous_integral_sub_le
    (show 0 < ε / 3 / (‖a‖ + 1) by positivity)
  have t : ‖a‖ * (∫ y, ‖f y - g y‖ ∂ρ) ≤ ε / 3 := by
    have r := (le_div_iff₀ (by positivity : 0 < ‖a‖ + 1)).mp d
    have n : 0 ≤ ∫ y, ‖f y - g y‖ ∂ρ := integral_nonneg fun _ => norm_nonneg _
    linarith only [r,n]
  have z := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp l
    (a * g.compContinuous ⟨q,c⟩)
  filter_upwards [h,Metric.tendsto_nhds.mp z (ε / 3) (by positivity)] with b v w
  apply lt_of_le_of_lt (dist_triangle _ (∫ x, a x * g (q x) ∂(μ b : Measure X)) _)
  have r := (projected_error a c.measurable v j i).trans t
  have s := (projected_error a c.measurable k j i).trans t
  rw [dist_comm] at s
  have m : dist (∫ x, a x * g (q x) ∂(μ b : Measure X))
      (∫ x, a x * g (q x) ∂(ν : Measure X)) < ε / 3 := w
  have n := dist_triangle (∫ x, a x * g (q x) ∂(μ b : Measure X))
    (∫ x, a x * g (q x) ∂(ν : Measure X)) (∫ x, a x * f (q x) ∂(ν : Measure X))
  linarith only [r,s,m,n]

end Gross.Transition

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
