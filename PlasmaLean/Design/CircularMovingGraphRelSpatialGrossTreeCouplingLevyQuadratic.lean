/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLevyTaylor

/-! # Quadratic increments and errors on a single path -/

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

theorem jump_identity (X : I → Ω → ℝ) (e : v ≤ w) (n : ℕ) (z : Ω) :
    (∑ j ∈ Finset.range (n+1), jump X e n j z ^ 2) =
      X w z ^ 2 - X v z ^ 2 - 2 * partSum X e n (n+1) z := by
  let u j := X (point e n j) z ^ 2
  have h := Finset.sum_range_sub u (n+1)
  have d : u (n+1) - u 0 = X w z ^ 2 - X v z ^ 2 := by simp [u]
  rw [←d,←h,partSum,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold jump weightedChange u
  ring

theorem err_sum_bound (X : I → Ω → ℝ) (e : v ≤ w) (n : ℕ) (z : Ω) :
    (∑ j ∈ Finset.range (n+1), ‖err (jump X e n j z)‖) ≤
      4 * (peak X e n z * X w z ^ 2 - 2 * (peak X e n z * partSum X e n (n+1) z)) := by
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1), 4 * peak X e n z * jump X e n j z ^ 2 := by
      apply Finset.sum_le_sum
      intro j h
      apply (err_estimate _).trans
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (peak_ge X e (Finset.mem_range.mp h) z) (by norm_num)) (sq_nonneg _)
    _ ≤ _ := by
      rw [←Finset.mul_sum,jump_identity]
      linarith [mul_nonneg (peak_nonneg X e n z) (sq_nonneg (X v z))]

theorem Law.err_integrable (p : Law μ ℱ X c) (v w : I) :
    Integrable (fun z => err (X w z - X v z)) μ := by
  have d := p.process.change_two v w
  have r : Continuous err := by unfold err quadratic osc; fun_prop
  apply (d.integrable_sq.const_mul 4).mono' (r.comp_aestronglyMeasurable d.aestronglyMeasurable)
  exact Eventually.of_forall fun z => by
    apply (err_estimate _).trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact mul_le_of_le_one_right (by norm_num) (min_le_left ..)

theorem Law.err_sum_integrable (p : Law μ ℱ X c) (e : v ≤ w) (n : ℕ) :
    Integrable (fun z => ∑ j ∈ Finset.range (n+1), ‖err (jump X e n j z)‖) μ :=
  integrable_finsetSum _ fun j _ => (p.err_integrable (point e n j) (point e n (j+1))).norm

end Levy

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
