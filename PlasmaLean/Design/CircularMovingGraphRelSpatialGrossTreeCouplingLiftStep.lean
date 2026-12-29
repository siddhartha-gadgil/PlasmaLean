/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLiftSum

/-! # The finite stochastic sum has the left endpoint covariance density -/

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

theorem TimeLaw.held_sum (ρ : TimeLaw μ Z) (F : I → Ω → ℝ) {n k : ℕ}
    (a : k ≤ 10*(n+1)) (z : Z) :
    (∑ j ∈ Finset.range k, ρ.held (F (meshTime n j)) (meshTime n j) (meshTime n (j+1)) z) =
      (ρ.span clockZero (meshTime n k)).indicator (ρ.leftValue F n) z := by
  induction k with
  | zero => simp [span,clockZero,meshTime]
  | succ k ih =>
    rw [Finset.sum_range_succ,ih (Nat.le_of_succ_le a)]
    by_cases h : z ∈ ρ.span (meshTime n k) (meshTime n (k+1))
    · have e : z ∉ ρ.span clockZero (meshTime n k) := fun d => h.1.not_ge d.2
      have f : z ∈ ρ.span clockZero (meshTime n (k+1)) :=
        ⟨lt_of_le_of_lt (meshTime n k).property.1 h.1,h.2⟩
      rw [Set.indicator_of_notMem e,zero_add,held,Set.indicator_of_mem h,
        Set.indicator_of_mem f,TimeLaw.leftValue,leftEnd_eq a h]
      rfl
    have e : z ∈ ρ.span clockZero (meshTime n (k+1)) ↔ z ∈ ρ.span clockZero (meshTime n k) := by
      exact ⟨fun d => ⟨d.1,le_of_not_gt fun q => h ⟨q,d.2⟩⟩,
        fun d => ⟨d.1,d.2.trans (mesh_order a)⟩⟩
    rw [held,Set.indicator_of_notMem h,add_zero]
    by_cases b : z ∈ ρ.span clockZero (meshTime n k)
    · rw [Set.indicator_of_mem b,Set.indicator_of_mem (e.mpr b)]
    rw [Set.indicator_of_notMem b,Set.indicator_of_notMem (mt e.mp b)]

theorem Covariation.sums [IsFiniteMeasure μ] (p : Covariation ρ ℱ X Y g)
    (F : I → Ω → ℝ) (d : ∀ v, Multiplier ℱ μ v (F v)) (n : ℕ) :
    Covariation ρ ℱ (Stochastic.sums X F n) Y (ρ.leftValue F n * g) := by
  have e := Covariation.sum (Finset.range (10*(n+1)))
    (fun k => Stochastic.gain X (F (meshTime n k)) (meshTime n k) (meshTime n (k+1)))
    (fun k => ρ.held (F (meshTime n k)) (meshTime n k) (meshTime n (k+1)) * g)
    p.right (fun _ h => p.gain (mesh_order (Finset.mem_range.mp h)) (d _))
  apply e.congr
  filter_upwards [ρ.time] with z h
  have a : z ∈ ρ.span clockZero (meshTime n (10*(n+1))) := by
    change ρ.stamp z ∈ Ioc 0 (instant (tick n (10*(n+1))))
    rw [tick_end]
    exact h
  rw [← Finset.sum_mul,Pi.mul_apply,Pi.mul_apply,Finset.sum_apply,ρ.held_sum F le_rfl,
    Set.indicator_of_mem a]

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
