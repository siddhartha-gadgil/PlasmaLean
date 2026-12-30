/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedStoppingContact
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingPathMotion
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointOccupation

/-! # Recovering time occupation directly from the active process law -/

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

def spanTime := {z : Book × ℝ | z.2 ∈ Icc (z.1 first).1 (z.1 last).1}

theorem spanTime_meas : MeasurableSet spanTime :=
  (measurableSet_le ((measurable_pi_apply first).comp measurable_fst).fst
    measurable_snd).inter (measurableSet_le measurable_snd
      ((measurable_pi_apply last).comp measurable_fst).fst)

def exposure (P : Measure Book) :=
  (P.prod (volume.restrict (Ioc (0:ℝ) 10))).restrict spanTime

theorem occupation (p : Process D y i P) (d : Regular D) :
    MeasurePreserving recovered (exposure P) (occupied D y i 0 10) := by
  have := p.finite
  refine ⟨recovered_meas,?_⟩
  ext V m
  have j : Measurable (V.indicator (1 : State → ℝ≥0∞)) := measurable_const.indicator m

  rw [Measure.map_apply recovered_meas m,exposure,Measure.restrict_apply (recovered_meas m),
    Measure.prod_apply_symm ((recovered_meas m).inter spanTime_meas),
    ← lintegral_indicator_one m,Joint.Renewal.full_occupation d y i j]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t e
  have k : Measurable (fun z => travel z t) :=
    recovered_meas.comp measurable_prodMk_right
  rw [lintegral_indicator_one m,← p.active t ⟨e.1.le,e.2⟩,
    Measure.map_apply k m,Measure.restrict_apply (k m)]
  rfl

theorem support (p : Process D y i P) :
    ∀ᵐ z ∂P, lived z ⊆ Ioc (0:ℝ) 10 := by
  filter_upwards [p.histories] with z h
  have l : z first ∈ chamber D y i 0 10 := by
    rw [← h.2.1 first]
    exact h.2.2.2.2.2.1 _ first.property
  have r : z last ∈ chamber D y i 0 10 := by
    rw [← h.2.1 last]
    exact h.2.2.2.2.2.1 _ last.property
  exact Ioc_subset_Ioc l.1.1 r.1.2

end Process

end Kinetic
end Gross.Tree
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
