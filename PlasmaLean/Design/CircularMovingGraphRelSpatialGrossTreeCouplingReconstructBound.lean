/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingReconstructCriterion

/-! # Uniform path estimates for recovering the momentum from normalized noise -/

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

theorem MatrixLaw.error_energy [IsFiniteMeasure μ] (p : MatrixLaw ρ ℱ X T σ π)
    (a : Row ρ ℱ T H Y) (h : FixedRow ρ π H) :
    (∫ z, (Y clockEnd z - X clockEnd z)^2 ∂μ) =
      ∫ z, rowDifference H σ z ∂ρ.law := by
  simpa only [sq,Pi.sub_apply] using (p.error a h).terminal

theorem MatrixLaw.error_time [IsFiniteMeasure μ] (p : MatrixLaw ρ ℱ X T σ π)
    (a : Row ρ ℱ T H Y) (h : FixedRow ρ π H) (v : I) :
    (∫ z, (Y v z - X v z)^2 ∂μ) ≤ ∫ z, rowDifference H σ z ∂ρ.law :=
  ((p.error a h).left.terminal_le v).trans_eq (p.error_energy a h)

theorem MatrixLaw.error_path [IsFiniteMeasure μ] (p : MatrixLaw ρ ℱ X T σ π)
    (a : Row ρ ℱ T H Y) (h : FixedRow ρ π H) {ε : ℝ≥0} (e : 0 < ε) :
    μ {z | ∃ v, (ε:ℝ) < dist (Y v z) (X v z)} ≤
      ENNReal.ofReal (∫ z, rowDifference H σ z ∂ρ.law) / ((ε^2:ℝ≥0) : ℝ≥0∞) := by
  have b := (p.error a h).left
  simpa only [Pi.sub_apply,dist_eq_norm,p.error_energy a h] using
    maximal_bound b.adapted b.square b.continuous e

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
