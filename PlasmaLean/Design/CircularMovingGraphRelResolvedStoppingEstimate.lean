/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedStoppingEntry

/-! # A common charge against entries and occupation for every stopping time -/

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

theorem estimate (p : Process D y i P) (d : Regular D) (c : Continuous χ)
    (h : u ∈ tests y i)
    (k : ∀ z ∈ chamber D y i 0 10, |u.1 z - χ z.2.1| ≤ A) (t : I) :
    (∫ z, realCorrected u t z + allowance A u z ∂P) ≤
      (∫ z, χ z.2.1 ∂incoming D y i 0 10) +
      2*A*(incoming D y i 0 10).real univ + ∫ z, |u.2.1 z| ∂occupied D y i 0 10 := by
  have := p.finite
  have := incoming_finite d y i 0 10
  have r := compact d y i 0 10
  have q := incoming_inside d y i (by norm_num : (0:ℝ) ≤ 10)
  have g : Continuous (fun z : State => χ z.2.1) := c.comp (continuous_fst.comp continuous_snd)
  have b : (∫ z, u.1 z ∂incoming D y i 0 10) ≤ ∫ z, χ z.2.1 + A ∂incoming D y i 0 10 := by
    refine integral_mono_ae (compact_int r q (regularity d h).1)
      (compact_int r q (g.add continuous_const)) ?_
    filter_upwards [q] with z l
    linarith only [(abs_le.mp (k _ l)).2]
  rw [integral_add (compact_int r q g) (integrable_const A),integral_const,smul_eq_mul] at b
  rw [integral_add ((p.equation _ h).1.integrable t) (p.allowance_int d h A),
    p.corrected_mean d h t,p.allowance_mean d h A,p.mass]
  linarith only [b]

theorem readout_nonneg (p : Process D y i P) (n : ∀ x ∈ closure D, 0 ≤ χ x) (t : I) :
    ∀ᵐ z ∂P, 0 ≤ readout χ t z := by
  filter_upwards [p.histories] with z h
  exact n _ (h.2.2.2.2.2.1 _ t.property).2.1

end Process

end Kinetic
end Gross.Tree
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
