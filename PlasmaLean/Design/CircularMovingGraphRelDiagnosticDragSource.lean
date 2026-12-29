/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticDragDetectors

/-! # Exact pulse birth weights for the continuous drag comparison -/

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
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace Diagnostic

open ReactionLaw PlasmaLean.Contract

namespace Drag

variable {a : Preparation} {c N t : ℝ} (z : Zone a c N)

/-- The same two depleted fuel momenta and isotropic collision mark
as the alpha-emission source, with time written as final time minus age. -/
def births (t : ℝ) (x : Draw) (u : ℝ) : ℝ :=
  birthWeight c a.θ (0.01*N) z.u z.v (t-u) x

def active (a : Preparation) (c : ℝ) : Set Draw :=
  {x | Kernel.kernel c a.θ x.1 ≠ 0}

def marks (a : Preparation) (c : ℝ) : Measure Draw :=
  (trials a.ht).restrict (active a c)

instance finite_marks : IsFiniteMeasure (marks a c) := by
  unfold marks
  infer_instance

theorem measurable_births : Measurable (Function.uncurry (births z t)) := by
  have b := event_source z.d (outAlpha_measurable a.θ)
  have w : Measurable (fun p : ℝ × Draw =>
      birthWeight c a.θ (0.01*N) z.u z.v p.1 p.2) :=
    measurable_uncurry_of_continuous_of_measurable b.cont b.meas
  have j : Measurable (fun v : Draw × ℝ => (t-v.2,v.1)) :=
    (measurable_const.sub measurable_snd).prodMk measurable_fst
  change Measurable ((fun p : ℝ × Draw =>
    birthWeight c a.θ (0.01*N) z.u z.v p.1 p.2) ∘ (fun v : Draw × ℝ => (t-v.2,v.1)))
  exact w.comp j

include z in
theorem measurable_active : MeasurableSet (active a c) :=
  ((z.d.kernel.comp measurable_fst) (measurableSet_singleton 0)).compl

theorem births_eq (t u : ℝ) :
    (∫ x, births z t x u ∂marks a c) = ∫ x, births z t x u ∂trials a.ht := by
  unfold marks
  rw [← integral_indicator (measurable_active z)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x ∈ active a c
  · rw [indicator_of_mem h]
  have k : Kernel.kernel c a.θ x.1 = 0 := not_ne_iff.mp h
  rw [indicator_of_notMem h]
  simp [births,birthWeight,Bath.Burn.events,k]

theorem births_cap (t u : ℝ) (x : Draw) : births z t x u ∈ Icc 0 1 :=
  (event_source z.d (outAlpha_measurable a.θ)).capped (t-u) x

end Drag

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
