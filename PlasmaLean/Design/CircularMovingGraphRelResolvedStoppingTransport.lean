/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedStoppingGate

/-! # Distinct charged wall arrivals after the electron gate -/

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
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory
open scoped Classical

namespace Process

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4} {P : Measure Book}
  {χ : Space → ℝ} {g : State → ℝ} {u : Transition.Jet State} {A : ℝ}

open Matched.Resolved

variable {E : Measure Book} {B C F K : ℝ} {ψ : Space → ℝ}

/-- Two ordered collars suffice. Electron occupation controls the births
of the target species. The target collar then charges one wall contact
per path. Electron creation and removal cancel in the first estimate. -/
theorem transport (p : Process D y i P) (e : Process D y 2 E)
    (d : Regular D) (a : Continuous ψ) (c : Continuous χ)
    (n : ∀ x, 0 ≤ χ x) (o : ∀ x, χ x ≤ ψ x) (k : 0 ≤ K)
    (b : WallBirth.Inheritance y K)
    (g : WallBirth.Balance y) (w : ∀ x ∈ U, 1 ≤ χ x)
    (h₁ : (∫ z, ψ z.2.1 ∂sample D y 2 0) = 0)
    (h₂ : (∫ z, χ z.2.1 ∂sample D y i 0) = 0)
    (j₁ : ∀ ε > (0:ℝ), ∃ u ∈ tests y 2,
      (∀ z ∈ chamber D y 2 0 10, |u.1 z - ψ z.2.1| ≤ C) ∧
      (∫ z, |u.2.1 z| ∂occupied D y 2 0 10) ≤ F + ε)
    (j₂ : ∀ ε > (0:ℝ), ∃ u ∈ tests y i,
      (∀ z ∈ chamber D y i 0 10, |u.1 z - χ z.2.1| ≤ A) ∧
      (∫ z, |u.2.1 z| ∂occupied D y i 0 10) ≤ B + ε) :
    P.real {z | ∃ t ∈ I, particlePosition z t ∈ U} ≤
      (2*A*(incoming D y i 0 10).real univ + B) +
        K * 10 * (2*C*(incoming D y 2 0 10).real univ + F) := by
  have u := gate d a c n o k b i
  have v := e.electron_integrated d a g j₁
  rw [h₂,zero_add] at u
  rw [h₁,zero_add] at v
  refine le_trans (p.hit_limit d c (fun x _ => n x) w j₂) ?_
  linarith only [u.trans (mul_le_mul_of_nonneg_left v k)]

end Process

end Kinetic
end Gross.Tree
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
