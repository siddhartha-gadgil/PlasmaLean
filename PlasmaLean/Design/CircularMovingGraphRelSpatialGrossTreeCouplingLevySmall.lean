/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLevyPeak

/-! # Smallness of the largest increment tested on an integrable weight -/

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

theorem Law.peak_two (p : Law μ ℱ X c) (e : v ≤ w) (n : ℕ) :
    MemLp (peak X e n) 2 μ := by
  apply MemLp.of_bound (p.peak_meas e n).aestronglyMeasurable 1
  exact Eventually.of_forall fun z => by
    rw [Real.norm_of_nonneg (peak_nonneg ..)]
    exact peak_le ..

omit [IsFiniteMeasure μ] in
theorem Law.peak_test (p : Law μ ℱ X c) (e : v ≤ w) (a : Integrable f μ) :
    Tendsto (fun n => ∫ z, peak X e n z * f z ∂μ) atTop (𝓝 0) := by
  have q : (0:ℝ) = ∫ _z, (0:ℝ) ∂μ := (integral_zero ..).symm
  rw [q]
  apply tendsto_integral_of_dominated_convergence (fun z => ‖f z‖)
  · exact fun n => (p.peak_meas e n).aestronglyMeasurable.mul a.aestronglyMeasurable
  · exact a.norm
  · intro n
    exact Eventually.of_forall fun z => by
      rw [norm_mul,Real.norm_of_nonneg (peak_nonneg ..)]
      exact mul_le_of_le_one_left (norm_nonneg _) (peak_le ..)
  filter_upwards [p.process.continuous] with z d
  simpa only [zero_mul] using (peak_limit X e d).mul_const (f z)

omit [IsFiniteMeasure μ] in
theorem norm_pair (b : MemLp f 2 μ) : ‖b.toLp f‖ = Real.sqrt (∫ z, f z ^ 2 ∂μ) := by
  simp only [sq,← inner_pair b b]
  rw [real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

theorem Law.peak_small (p : Law μ ℱ X c) (e : v ≤ w) :
    Tendsto (fun n => ‖(p.peak_two e n).toLp (peak X e n)‖) atTop (𝓝 0) := by
  have r := p.peak_test e (integrable_const (1:ℝ))
  simp only [mul_one] at r
  have k (n : ℕ) : (∫ z, peak X e n z ^ 2 ∂μ) ≤ (∫ z, peak X e n z ∂μ) := by
    apply integral_mono (p.peak_two e n).integrable_sq
      ((p.peak_two e n).integrable (by norm_num))
    intro z
    simp only [sq]
    exact mul_le_of_le_one_left (peak_nonneg ..) (peak_le ..)
  have l := squeeze_zero (fun n => integral_nonneg (μ:=μ) (fun z => sq_nonneg (peak X e n z))) k r
  simp only [norm_pair]
  simpa only [Real.sqrt_zero] using l.sqrt

theorem Law.peak_cross (p : Law μ ℱ X c) (a : 0 ≤ c) (e : v ≤ w) :
    Tendsto (fun n => ∫ z, peak X e n z * partSum X e n (n+1) z ∂μ) atTop (𝓝 0) := by
  have d := (p.peak_small e).mul_const (Real.sqrt (limitCost μ c * (w.val-v.val)))
  rw [zero_mul] at d
  refine squeeze_zero_norm (fun n => ?_) d
  obtain ⟨u,l⟩ := p.total_bound a e n
  rw [← inner_pair (p.peak_two e n) u]
  exact (norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left
    (by rw [norm_pair]; exact Real.sqrt_le_sqrt l) (norm_nonneg _))

end Levy

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
