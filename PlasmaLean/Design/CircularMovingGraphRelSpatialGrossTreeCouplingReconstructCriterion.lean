/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLiftRecord

/-! # An exact recovery criterion from conditional martingale covariances -/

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
variable {T : Fin 3 → I → Ω → ℝ} {σ H : Fin 3 → Z → ℝ}
    {π : Fin 3 → Fin 3 → Z → ℝ}

def rowEnergy (H : Fin 3 → Z → ℝ) (z : Z) := ∑ j, H j z ^ 2

/-- The martingale X has the variance of the specified row σ, correct
mixed covariances with the drivers T, and the drivers have covariance π. -/
structure MatrixLaw (ρ : TimeLaw μ Z) (ℱ : Filtration I mΩ)
    (X : I → Ω → ℝ) (T : Fin 3 → I → Ω → ℝ) (σ : Fin 3 → Z → ℝ)
    (π : Fin 3 → Fin 3 → Z → ℝ) : Prop where
  variance : Covariation ρ ℱ X X (rowEnergy σ)
  mixed : ∀ j, Covariation ρ ℱ (T j) X (σ j)
  tensor : ∀ j k, Covariation ρ ℱ (T j) (T k) (π j k)

/-- The approximating row acts only on the driver directions in which
covariance is the identity. This includes both the angular projector
case and a full Brownian covariance. -/
def FixedRow (ρ : TimeLaw μ Z) (π : Fin 3 → Fin 3 → Z → ℝ) (H : Fin 3 → Z → ℝ) :=
  ∀ k, ∀ᵐ z ∂ρ.law, (∑ j, H j z * π j k z) = H k z

def rowDifference (H σ : Fin 3 → Z → ℝ) := rowEnergy (H-σ)

theorem MatrixLaw.driver [IsFiniteMeasure μ] (p : MatrixLaw ρ ℱ X T σ π)
    (a : Row ρ ℱ T H Y) (h : FixedRow ρ π H) (k : Fin 3) :
    Covariation ρ ℱ (T k) Y (H k) :=
  ((a.covariation (fun j => p.tensor j k)).congr (h k)).flip

theorem MatrixLaw.error [IsFiniteMeasure μ] (p : MatrixLaw ρ ℱ X T σ π)
    (a : Row ρ ℱ T H Y) (h : FixedRow ρ π H) :
    Covariation ρ ℱ (Y-X) (Y-X) (rowDifference H σ) := by
  have v := (a.covariation (p.driver a h))
  have m := a.covariation p.mixed
  apply ((v.sub m.flip).flip.sub (m.sub p.variance).flip).congr
  refine Eventually.of_forall fun z => ?_
  simp only [rowDifference,rowEnergy,Pi.sub_apply,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
