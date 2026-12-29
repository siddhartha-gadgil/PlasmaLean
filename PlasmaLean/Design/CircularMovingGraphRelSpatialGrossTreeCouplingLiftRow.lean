/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLiftPhysical

/-! # Stochastic integration of matrix rows against three coordinates -/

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

/-- Scalar stochastic integral against three continuous martingales,
with an individual mean-square construction in each component. -/
def Row (ρ : TimeLaw μ Z) (ℱ : Filtration I mΩ)
    (M : Fin 3 → I → Ω → ℝ) (H : Fin 3 → Z → ℝ) (X : I → Ω → ℝ) : Prop :=
  ∃ V : Fin 3 → I → Ω → ℝ, (∀ j, Integral ρ ℱ (M j) (H j) (V j)) ∧ X = ∑ j, V j

variable {M : Fin 3 → I → Ω → ℝ} {H J : Fin 3 → Z → ℝ}

theorem row_exists [IsFiniteMeasure μ] (a : ∀ j, Covariation ρ ℱ (M j) (M j) (J j))
    {F : Fin 3 → ℕ → I → Ω → ℝ} (d : ∀ j, Approximation ρ ℱ (F j) (H j)) :
    ∃ X, Row ρ ℱ M H X := by
  choose V h using fun j => (a j).integrate (d j)
  exact ⟨_,V,h,rfl⟩

theorem Row.covariation [IsFiniteMeasure μ] (d : Row ρ ℱ M H X)
    (p : ∀ j, Covariation ρ ℱ (M j) Y (J j)) :
    Covariation ρ ℱ X Y (fun z => ∑ j, H j z * J j z) := by
  obtain ⟨V,h,rfl⟩ := d
  apply (Covariation.sum Finset.univ V (fun j => H j * J j) (p 0).right
    (fun j _ => (h j).covariation (p j))).congr
  exact Eventually.of_forall fun z => by simp [Finset.sum_apply]

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
