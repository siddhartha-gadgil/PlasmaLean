/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLiftFactor

/-! # Covariance densities carried on an auxiliary time measure -/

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

/-- A measured clock. The measure can be the actual marked occupation
law on live trajectories, or a product with ordinary laboratory time. -/
structure TimeLaw (μ : Measure Ω) (Z : Type) [MeasurableSpace Z] where
  law : Measure Z
  base : Z → Ω
  stamp : Z → ℝ
  base_meas : Measurable base
  stamp_meas : Measurable stamp
  lift : ∀ {p : Ω → Prop}, (∀ᵐ z ∂μ, p z) → ∀ᵐ z ∂law, p (base z)
  time : ∀ᵐ z ∂law, stamp z ∈ Ioc (0:ℝ) 10

variable {ρ : TimeLaw μ Z}

def TimeLaw.span (ρ : TimeLaw μ Z) (v w : I) : Set Z :=
  ρ.stamp ⁻¹' Ioc v.val w.val

theorem TimeLaw.span_meas (ρ : TimeLaw μ Z) (v w : I) : MeasurableSet (ρ.span v w) :=
  ρ.stamp_meas measurableSet_Ioc

/-- A continuous martingale in L², with zero initial value. -/
structure SquareMartingale (ℱ : Filtration I mΩ) (μ : Measure Ω) (X : I → Ω → ℝ) : Prop where
  adapted : Martingale X ℱ μ
  square : ∀ v, MemLp (X v) 2 μ
  continuous : ∀ᵐ z ∂μ, Continuous (fun v => X v z)
  initial : X clockZero =ᵐ[μ] 0

/-- A bounded multiplier available at one observation time. -/
structure Multiplier (ℱ : Filtration I mΩ) (μ : Measure Ω) (v : I) (f : Ω → ℝ) : Prop where
  adapted : StronglyMeasurable[ℱ v] f
  bound : ∃ C : ℝ, ∀ᵐ z ∂μ, ‖f z‖ ≤ C

/-- Covariation specified by all bounded past multipliers on deterministic intervals.
The expectation on the right is on the auxiliary marked measure. -/
structure Covariation (ρ : TimeLaw μ Z) (ℱ : Filtration I mΩ)
    (X Y : I → Ω → ℝ) (g : Z → ℝ) : Prop where
  left : SquareMartingale ℱ μ X
  right : SquareMartingale ℱ μ Y
  integrable : Integrable g ρ.law
  increments : ∀ v w : I, v ≤ w → ∀ f, Multiplier ℱ μ v f →
    (∫ z, f z * ((X w z - X v z) * (Y w z - Y v z)) ∂μ) =
      ∫ z in ρ.span v w, f (ρ.base z) * g z ∂ρ.law

theorem SquareMartingale.change_two (p : SquareMartingale ℱ μ X) (v w : I) :
    MemLp (X w - X v) 2 μ := (p.square w).sub (p.square v)

theorem Covariation.flip (p : Covariation ρ ℱ X Y g) :
    Covariation ρ ℱ Y X g := by
  refine ⟨p.right,p.left,p.integrable,?_⟩
  intro v w a E b
  simp_rw [mul_comm (Y w _ - Y v _)]
  exact p.increments _ _ a _ b

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
