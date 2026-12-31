/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallTwoTests

/-! # Marginal and contact bounds with a relative charge at entry -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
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
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join
open Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory

namespace Process

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4} {P : Measure Book}
  {χ : Space → ℝ} {g : State → ℝ} {u : Transition.Jet State} {A : ℝ}

open Matched.Resolved

variable {E : Measure Book} {B C F K : ℝ} {ψ : Space → ℝ}

variable {κ R : ℝ}

/-- The corrected test incurs three charges, the uncorrected entry
value with small relative error κ, a fraction of the occupation of the
same barrier, and an absolute remainder R. -/
def charge (D : Set Space) (y : SI.System W) (i : Fin 4)
    (χ : Space → ℝ) (κ R : ℝ) : ℝ :=
  (1 + κ) * (∫ z, χ z.2.1 ∂incoming D y i 0 10) +
    (∫ z, χ z.2.1 ∂occupied D y i 0 10) / 40 + R

structure Charged (D : Set Space) (y : SI.System W) (i : Fin 4) (P : Measure Book)
    (χ : Space → ℝ) (κ R : ℝ) : Prop where
  marginal : ∀ t ∈ I, (∫ z, χ z.2.1 ∂Kinetic.snapshot D y i t) ≤ charge D y i χ κ R
  stopped : ∀ U : Set Space, (∀ x ∈ U, 1 ≤ χ x) →
    P.real {z | ∃ t ∈ I, particlePosition z t ∈ U} ≤ charge D y i χ κ R

theorem charged (p : Process D y i P) (d : Regular D)
    (c : Continuous χ) (n : ∀ x, 0 ≤ χ x) (h : u ∈ tests y i)
    (j₁ : ∀ z ∈ chamber D y i 0 10, χ z.2.1 ≤ u.1 z + A)
    (j₂ : ∀ z ∈ chamber D y i 0 10, u.1 z ≤ (1 + κ) * χ z.2.1 + A)
    (paid : 2 * A * (incoming D y i 0 10).real univ + (∫ z, |u.2.1 z| ∂occupied D y i 0 10) ≤
      (∫ z, χ z.2.1 ∂occupied D y i 0 10) / 40 + R) : Charged D y i P χ κ R := by
  obtain ⟨m, l⟩ := p.sandwich d c (continuous_const.mul c) n h j₁ j₂
  have bound : (∫ z, (1 + κ) * χ z.2.1 ∂incoming D y i 0 10) +
      2 * A * (incoming D y i 0 10).real univ + (∫ z, |u.2.1 z| ∂occupied D y i 0 10) ≤
      charge D y i χ κ R := by
    rw [integral_const_mul, charge]
    linarith only [paid]
  exact ⟨fun t ht => (m t ht).trans bound, fun V k => (l V k).trans bound⟩

end Process

end Kinetic
end Gross.Tree
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
