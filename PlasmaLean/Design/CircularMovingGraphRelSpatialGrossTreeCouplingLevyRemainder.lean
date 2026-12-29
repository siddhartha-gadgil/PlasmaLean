/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLevyQuadratic

/-! # Vanishing sum of expected remainders without fourth moment hypotheses -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory

namespace Stochastic

variable {Ω Z : Type} {mΩ : MeasurableSpace Ω} {mZ : MeasurableSpace Z}
    {ℱ : Filtration I mΩ} {μ : Measure Ω} {v w s t : I}
    {X Y U V : I → Ω → ℝ} {f h : Ω → ℝ} {g k : Z → ℝ}
variable {ρ : TimeLaw μ Z} {E : Set Ω}
namespace Levy

variable {c : ℝ} {n j : ℕ} {a b : I}

variable [IsFiniteMeasure μ]

theorem Law.bound_error (p : Law μ ℱ X c) (a : 0 ≤ c) (e : v ≤ w) (n : ℕ) :
    (∫ z, ∑ j ∈ Finset.range (n+1), ‖err (jump X e n j z)‖ ∂μ) ≤
      4 * ((∫ z, peak X e n z * X w z ^ 2 ∂μ) -
      2 * (∫ z, peak X e n z * partSum X e n (n+1) z ∂μ)) := by
  have r : Integrable (fun z => peak X e n z * X w z ^ 2) μ := by
    apply (p.process.square w).integrable_sq.bdd_mul (p.peak_meas e n).aestronglyMeasurable
      (c:=1)
    exact Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (peak_nonneg ..)]
      exact peak_le ..
  have u : Integrable (fun z => 2 * (peak X e n z * partSum X e n (n+1) z)) μ :=
    ((p.peak_two e n).integrable_mul (p.total_bound a e n).1).const_mul 2
  rw [←integral_const_mul (2:ℝ),←integral_sub r u,←integral_const_mul]
  exact integral_mono (p.err_sum_integrable e n) ((r.sub u).const_mul 4) (err_sum_bound X e n)

/-- Only continuity and conditional second moments are used. In particular
the argument does not assume any higher moment or Gaussian tail bound. -/
theorem Law.errors_vanish (p : Law μ ℱ X c) (a : 0 ≤ c) (e : v ≤ w) :
    Tendsto (fun n => ∫ z, ∑ j ∈ Finset.range (n+1), ‖err (jump X e n j z)‖ ∂μ)
      atTop (𝓝 0) := by
  have h := ((p.peak_test e (p.process.square w).integrable_sq).sub
    ((p.peak_cross a e).const_mul 2)).const_mul 4
  rw [mul_zero,sub_zero,mul_zero] at h
  exact squeeze_zero (fun n => integral_nonneg (fun _ =>
    Finset.sum_nonneg (fun _ _ => norm_nonneg _))) (p.bound_error a e) h

end Levy

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
