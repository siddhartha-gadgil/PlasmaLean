/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedStoppingElectron
public import PlasmaLean.Design.CircularMovingGraphRelResolvedStoppingSlices

/-! # Integrated electron exposure with exact cancellation of births -/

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

theorem occupation_bound {C : ℝ} (d : Regular D) (y : SI.System W) (i : Fin 4)
    (c : Continuous χ) (a : ∀ t ∈ I, (∫ z, χ z.2.1 ∂sample D y i t) ≤ C) :
    (∫ z, χ z.2.1 ∂occupied D y i 0 10) ≤ 10 * C := by
  have := occupied_finite d y i 0 10
  have g : Continuous (fun z : State => χ z.2.1) := c.comp (continuous_fst.comp continuous_snd)
  have j := compact_int (compact d y i 0 10) (occupied_inside d y i 0 10) g
  obtain ⟨k,q⟩ := slices d y i g.measurable j
  have m : (∫ _ in Ioc (0:ℝ) 10, C) = 10 * C := by
    rw [setIntegral_const,smul_eq_mul,measureReal_def,Real.volume_Ioc]
    norm_num
  rw [q,← m]
  refine integral_mono_ae k (integrable_const _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t l
  exact a t ⟨l.1.le,l.2⟩

theorem electron_integrated {B : ℝ} (p : Process D y 2 P) (d : Regular D) (c : Continuous χ)
    (b : WallBirth.Balance y)
    (j : ∀ ε > (0:ℝ), ∃ u ∈ tests y 2,
      (∀ z ∈ chamber D y 2 0 10, |u.1 z - χ z.2.1| ≤ A) ∧
      (∫ z, |u.2.1 z| ∂occupied D y 2 0 10) ≤ B + ε) :
    (∫ z, χ z.2.1 ∂occupied D y 2 0 10) ≤
      10 * ((∫ z, χ z.2.1 ∂sample D y 2 0) + 2*A*(incoming D y 2 0 10).real univ + B) :=
  occupation_bound d y 2 c (p.electron_limit d c b j)

end Process

end Kinetic
end Gross.Tree
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
