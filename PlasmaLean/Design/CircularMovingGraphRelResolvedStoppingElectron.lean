/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedStoppingBalance

/-! # Electron location estimate at every deterministic time -/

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

theorem electron (p : Process D y 2 P) (d : Regular D) (c : Continuous χ)
    (b : WallBirth.Balance y)
    (h : u ∈ tests y 2)
    (k : ∀ z ∈ chamber D y 2 0 10, |u.1 z - χ z.2.1| ≤ A) (t : ℝ) (l : t ∈ I) :
    (∫ z, χ z.2.1 ∂sample D y 2 t) ≤
      (∫ z, χ z.2.1 ∂sample D y 2 0) + 2*A*(incoming D y 2 0 10).real univ +
        ∫ z, |u.2.1 z| ∂occupied D y 2 0 10 := by
  have := p.finite
  have := snapshot_finite d y 2 t
  let a : I := ⟨t,l⟩
  have g : Continuous (fun z : State => χ z.2.1) := c.comp (continuous_fst.comp continuous_snd)
  have j := compact_int (compact d y 2 0 10) (snapshot_inside d y 2 l) g
  have v : Measurable (fun z : Book => travel z t) :=
    recovered_meas.comp measurable_prodMk_right
  have r := j
  rw [← p.snapshot t l] at r
  have h' : (∫ z, χ z.2.1 ∂Kinetic.snapshot D y 2 t) ≤
      (∫ z, χ z.2.1 ∂incoming D y 2 0 10) +
      2*A*(incoming D y 2 0 10).real univ + ∫ z, |u.2.1 z| ∂occupied D y 2 0 10 := by
    refine le_trans ?_ (p.estimate d c h k a)
    rw [← p.snapshot t l,integral_map v.aemeasurable g.measurable.aestronglyMeasurable]
    exact integral_mono_ae (r.comp_measurable v)
      (((p.equation _ h).1.integrable a).add (p.allowance_int d h A)) (p.upper d h k a)
  rw [Kinetic.snapshot] at j
  obtain ⟨l₁,l₂⟩ := integrable_add_measure.mp j
  rw [Kinetic.snapshot,integral_add_measure l₁ l₂,cancel d c b t l] at h'
  linarith only [h']

theorem electron_limit {B : ℝ} (p : Process D y 2 P) (d : Regular D) (c : Continuous χ)
    (b : WallBirth.Balance y)
    (j : ∀ ε > (0:ℝ), ∃ u ∈ tests y 2,
      (∀ z ∈ chamber D y 2 0 10, |u.1 z - χ z.2.1| ≤ A) ∧
      (∫ z, |u.2.1 z| ∂occupied D y 2 0 10) ≤ B + ε) (t : ℝ) (l : t ∈ I) :
    (∫ z, χ z.2.1 ∂sample D y 2 t) ≤
      (∫ z, χ z.2.1 ∂sample D y 2 0) + 2*A*(incoming D y 2 0 10).real univ + B := by
  apply le_of_forall_pos_le_add
  intro ε e
  obtain ⟨u,h,k,v⟩ := j ε e
  refine le_trans (p.electron d c b h k t l) ?_
  linarith only [v]

end Process

end Kinetic
end Gross.Tree
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
