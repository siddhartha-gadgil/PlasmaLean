/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedStoppingAllowance

/-! # The compensated expectation starts at the measured incoming law -/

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

theorem entry_map (p : Process D y i P) :
    P.map (fun z => z first) = incoming D y i 0 10 := p.entries

theorem mass (p : Process D y i P) : P.real univ = (incoming D y i 0 10).real univ := by
  rw [← p.entry_map,measureReal_def,measureReal_def,Measure.map_apply
    (measurable_pi_apply first) MeasurableSet.univ,preimage_univ]

theorem corrected_mean (p : Process D y i P) (d : Regular D) (h : u ∈ tests y i)
    (t : I) :
    (∫ z, realCorrected u t z ∂P) = ∫ z, u.1 z ∂incoming D y i 0 10 := by
  have := p.finite
  let j : I := ⟨0,by norm_num [I]⟩
  have v := (p.equation _ h).1.setIntegral_eq (show j ≤ t from t.property.1)
    (show MeasurableSet[available j] univ from MeasurableSet.univ)
  rw [setIntegral_univ,setIntegral_univ] at v
  rw [← v,← p.entry_map,integral_map (measurable_pi_apply first).aemeasurable
    (regularity d h).1.measurable.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [p.histories,(p.equation _ h).2] with z r a
  have k : travel z 0 = z first := by simpa only [instant_first] using r.2.1 first
  rw [a.1,compensatedAt]
  simp only [j,k,along,Ioc_self,empty_inter,setIntegral_empty,sub_zero]

end Process

end Kinetic
end Gross.Tree
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
