/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLevyPartition

/-! # The predictable transform of the Lévy process along subdivisions -/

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

def partSum (X : I → Ω → ℝ) (e : v ≤ w) (n k : ℕ) (z : Ω) :=
  ∑ j ∈ Finset.range k,
    weightedChange (X (point e n j)) X (point e n j) (point e n (j+1)) z

@[simp] theorem partSum_zero (X : I → Ω → ℝ) (e : v ≤ w) (n : ℕ) :
    partSum X e n 0 = 0 := by ext; simp [partSum]

theorem partSum_succ (X : I → Ω → ℝ) (e : v ≤ w) (n k : ℕ) :
    partSum X e n (k+1) = partSum X e n k +
      weightedChange (X (point e n k)) X (point e n k) (point e n (k+1)) := by
  ext z
  exact Finset.sum_range_succ _ _

theorem Law.sum_adapted (p : Law μ ℱ X c) (e : v ≤ w) (n k : ℕ) :
    StronglyMeasurable[ℱ (point e n k)] (partSum X e n k) := by
  induction k with
  | zero => rw [partSum_zero]; exact stronglyMeasurable_zero
  | succ k ih =>
    rw [partSum_succ]
    have a := ℱ.mono (point_mono e n (Nat.le_succ k))
    have b := (p.process.adapted.stronglyAdapted (point e n k)).mono a
    exact (ih.mono a).add (b.mul ((p.process.adapted.stronglyAdapted _).sub b))

variable [IsFiniteMeasure μ]

theorem Law.sum_bound (p : Law μ ℱ X c) (a : 0 ≤ c) (e : v ≤ w) (n k : ℕ) :
    MemLp (partSum X e n k) 2 μ ∧ (∫ z, partSum X e n k z ^ 2 ∂μ) ≤
      limitCost μ c * ((point e n k).val-v.val) := by
  induction k with
  | zero =>
    rw [partSum_zero]
    exact ⟨MemLp.zero,by simp⟩
  | succ k ih =>
    rw [partSum_succ]
    obtain ⟨u,l⟩ := p.grow a (point_mono e n (Nat.le_succ k)) (p.sum_adapted e n k) ih.1
    refine ⟨u,l.trans ?_⟩
    exact (add_le_add ih.2 le_rfl).trans_eq (by ring)

theorem Law.total_bound (p : Law μ ℱ X c) (a : 0 ≤ c) (e : v ≤ w) (n : ℕ) :
    MemLp (partSum X e n (n+1)) 2 μ ∧ (∫ z, partSum X e n (n+1) z ^ 2 ∂μ) ≤
      limitCost μ c * (w.val-v.val) := by
  simpa only [point_end] using p.sum_bound a e n (n+1)

end Levy

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
