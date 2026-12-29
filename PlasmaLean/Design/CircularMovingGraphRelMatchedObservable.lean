/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedPreparation

/-! # Transfer to the actual charge and Maxwell current observables -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Kernel

variable {a : Preparation} {c N : ℝ} (z : Zone a c N)
variable {q l P Rₘ C : ℝ} {J : Space} {S : Space →ₗ[ℝ] Space} {f : Densities}

theorem observables {l P : Space → ℝ} {J : Space → Space}
    {S : Space → Space →ₗ[ℝ] Space}
    {g : Space → Flight.Species.Seed (charges q)}
    (h : ∀ᵐ x, Prepared z q (l x) (P x) Rₘ C (J x) (S x) (g x))
    (F : Flight.Species.Total)
    (e : ∀ᵐ p ∂Flight.Species.ν, F p = (g p.1).val p.2) :
    ∀ᵐ x, (∫ y, F (x,y) * charges q y.1 ∂Flight.Species.μ) = 0 ∧
      Flight.Species.current masses (charges q) masses_pos F x = electric (J x) := by
  filter_upwards [h,Measure.ae_ae_of_ae_prod e,
    observe_eq masses (charges q) masses_pos F] with x hx ex eq
  constructor
  · refine Eq.trans (integral_congr_ae ?_) (g x).neutral
    filter_upwards [ex] with y hy
    exact congrArg (· * charges q y.1) hy
  refine eq.trans ((integral_congr_ae ?_).trans hx.current)
  filter_upwards [ex] with y hy
  exact congrArg (· • Flight.Species.weight masses (charges q) y) hy

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
