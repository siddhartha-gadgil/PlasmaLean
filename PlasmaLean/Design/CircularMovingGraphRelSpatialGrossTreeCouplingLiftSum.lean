/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLiftHeld

/-! # Finite sums of elementary stochastic integrals -/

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

theorem SquareMartingale.zero (ℱ : Filtration I mΩ) (μ : Measure Ω) :
    SquareMartingale ℱ μ 0 :=
  ⟨martingale_zero ℝ _ _,fun _ => MemLp.zero,Eventually.of_forall fun _ => continuous_const,
    EventuallyEq.rfl⟩

theorem Covariation.zero (p : SquareMartingale ℱ μ Y) (ρ : TimeLaw μ Z) :
    Covariation ρ ℱ 0 Y 0 := by
  refine ⟨SquareMartingale.zero ℱ μ,p,integrable_zero ..,?_⟩
  intros
  simp

theorem Covariation.sum {α : Type} (E : Finset α) (F : α → I → Ω → ℝ)
    (G : α → Z → ℝ) (p : SquareMartingale ℱ μ Y)
    (q : ∀ i ∈ E, Covariation ρ ℱ (F i) Y (G i)) :
    Covariation ρ ℱ (∑ i ∈ E, F i) Y (∑ i ∈ E, G i) := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    exact Covariation.zero p ρ
  | @insert a E b ih =>
    rw [Finset.sum_insert b,Finset.sum_insert b]
    exact (q a (Finset.mem_insert_self ..)).add
      (ih fun i m => q i (Finset.mem_insert_of_mem m))

def leftEnd (n : ℕ) (r : ℝ) : I := ⟨instant (preceding n r),(preceding n r).property⟩

def TimeLaw.leftValue (ρ : TimeLaw μ Z) (F : I → Ω → ℝ) (n : ℕ) (z : Z) :=
  F (leftEnd n (ρ.stamp z)) (ρ.base z)

def sums (X F : I → Ω → ℝ) (n : ℕ) :=
  ∑ k ∈ Finset.range (10*(n+1)), gain X (F (meshTime n k)) (meshTime n k) (meshTime n (k+1))

theorem mesh_order {n k : ℕ} (h : k < 10*(n+1)) :
    meshTime n k ≤ meshTime n (k+1) := instant_le.mpr (tick_step h).1

theorem leftEnd_eq {n k : ℕ} (h : k < 10*(n+1)) {z : Z}
    (a : z ∈ ρ.span (meshTime n k) (meshTime n (k+1))) :
    leftEnd n (ρ.stamp z) = meshTime n k := by
  apply Subtype.ext
  change instant (preceding n _) = instant (tick n k)
  rw [preceding_eq h a]

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
