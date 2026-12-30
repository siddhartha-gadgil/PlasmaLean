/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedStoppingActive
public import PlasmaLean.Design.CircularMovingGraphRelResolvedStoppingHit

/-! # Removing the regularization of the kinetic tests -/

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

variable {B : ℝ}

theorem hit_limit (p : Process D y i P) (d : Regular D) (c : Continuous χ)
    (n : ∀ x ∈ closure D, 0 ≤ χ x) (w : ∀ x ∈ U, 1 ≤ χ x)
    (j : ∀ ε > (0:ℝ), ∃ u ∈ tests y i,
      (∀ z ∈ chamber D y i 0 10, |u.1 z - χ z.2.1| ≤ A) ∧
      (∫ z, |u.2.1 z| ∂occupied D y i 0 10) ≤ B + ε) :
    P.real {z | ∃ t ∈ I, particlePosition z t ∈ U} ≤
      (∫ z, χ z.2.1 ∂incoming D y i 0 10) +
      2*A*(incoming D y i 0 10).real univ + B := by
  apply le_of_forall_pos_le_add
  intro ε e
  obtain ⟨u,h,k,v⟩ := j ε e
  refine le_trans (p.hit d c n w h k) ?_
  linarith only [v]

theorem active_limit (p : Process D y i P) (d : Regular D) (c : Continuous χ)
    (n : ∀ x ∈ closure D, 0 ≤ χ x)
    (j : ∀ ε > (0:ℝ), ∃ u ∈ tests y i,
      (∀ z ∈ chamber D y i 0 10, |u.1 z - χ z.2.1| ≤ A) ∧
      (∫ z, |u.2.1 z| ∂occupied D y i 0 10) ≤ B + ε) (t : ℝ) (l : t ∈ I) :
    (∫ z, χ z.2.1 ∂sample D y i t) ≤
      (∫ z, χ z.2.1 ∂incoming D y i 0 10) +
      2*A*(incoming D y i 0 10).real univ + B := by
  apply le_of_forall_pos_le_add
  intro ε e
  obtain ⟨u,h,k,v⟩ := j ε e
  refine le_trans (p.active_bound d c n h k t l) ?_
  linarith only [v]

end Process

end Kinetic
end Gross.Tree
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
