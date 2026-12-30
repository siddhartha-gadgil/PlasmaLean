/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedStoppingExposure

/-! # Mean drift over charged lifetimes -/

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

theorem mean (p : Process D y i P) (d : Regular D)
    (m : Measurable g) (k : Integrable g (occupied D y i 0 10)) :
    (∫ z, ∫ t in lived z, g (travel z t) ∂volume ∂P) =
      ∫ z, g z ∂occupied D y i 0 10 := by
  have := p.finite
  have q := p.occupation d
  have j : Integrable (spanTime.indicator (g ∘ recovered))
      (P.prod (volume.restrict (Ioc (0:ℝ) 10))) :=
    (integrable_indicator_iff spanTime_meas).mpr ((q.integrable_comp m.aestronglyMeasurable).mpr k)
  rw [← q.map_eq,integral_map q.measurable.aemeasurable m.aestronglyMeasurable,exposure]
  change _ = ∫ z in spanTime, (g ∘ recovered) z ∂P.prod (volume.restrict (Ioc (0:ℝ) 10))
  rw [← integral_indicator spanTime_meas,integral_prod _ j]
  apply integral_congr_ae
  filter_upwards [p.support] with z h
  change _ = ∫ t in Ioc (0:ℝ) 10,
    (Icc (z first).1 (z last).1).indicator (fun t => g (travel z t)) t
  unfold lived at h ⊢
  rw [integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr h]

theorem regularity (d : Regular D) (j : u ∈ tests y i) :
    Continuous u.1 ∧ Measurable u.2.1 ∧ Integrable u.2.1 (occupied D y i 0 10) := by
  induction j using Submodule.span_induction with
  | mem u h =>
    obtain ⟨α,φ,ψ,a,f,g,rfl⟩ := h
    exact ⟨tensor_cont y i a f g,tensor_meas y i a f g,tensor_int d y i a f g _ _⟩
  | zero => exact ⟨continuous_const,measurable_const,integrable_zero _ _ _⟩
  | add x y _ _ v w => exact ⟨v.1.add w.1,v.2.1.add w.2.1,v.2.2.add w.2.2⟩
  | smul c x _ v => exact ⟨continuous_const.smul v.1,measurable_const.smul v.2.1,
      v.2.2.smul c⟩

end Process

end Kinetic
end Gross.Tree
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
