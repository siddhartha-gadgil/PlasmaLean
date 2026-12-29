/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartArc

/-! # Exact occupation of an exponentially truncated auxiliary trajectory -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic.Joint
open ProbabilityTheory
open scoped ProbabilityTheory
open Rel.Kernel.Local Rel.Transfer
open Rel.Kernel.Local.Reaction (Outlet takeD takeT outlet_D outlet_T draws)
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic

open Renewal

variable {D W : Set Space} {y z : SI.System W} {i : Fin 4} {P : Parameters} {b : Calibrated}
    {w : ℝ → Space → Mild.Cell} {κ M L : ℝ} {a : State → ℝ}
    {F : Measure Book} {U : Fin 3 → I → Enlarged → ℝ}


variable {A : PhaseMoment.Field Space} {α : Fin 6 → ℝ} {u : Mild.Cell}


namespace Restart

variable {a₁ a₂ : ℝ → ℝ} {h : Space → ℝ} {c : Cuts.Capped W}


open Stochastic

variable {t : ℝ} {B : Set Enlarged} {f : State → ℝ≥0∞}


/-- A point in the exposure measure retains the full auxiliary path.
In particular the next identity holds with arbitrary conditioning
tests of that path, prior to sampling the candidate clock. -/
def exposure (F : Measure Book) :=
  ((enlargedLaw F).prod (labTime.withDensity survival)).restrict forward

def onArc := {x : Arc × ℝ | x.1 ∈ running x.2}

theorem onArc_meas : MeasurableSet onArc :=
  (measurableSet_le (origin_meas.comp measurable_fst.fst) measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst.snd)

def readTime (x : Arc × ℝ) : Arc := (x.1.1,x.2)

theorem readTime_meas : Measurable readTime := measurable_fst.fst.prodMk measurable_snd

theorem discounted_time : IsFiniteMeasure (labTime.withDensity survival) := by
  apply isFiniteMeasure_of_le labTime
  apply le_trans _ (withDensity_one (μ:=labTime)).le
  apply withDensity_mono
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r h
  exact survival_le h.1.le

instance [IsFiniteMeasure F] : IsFiniteMeasure (exposure F) :=
  let _ := discounted_time
  by unfold exposure; infer_instance

theorem exposure_eq (F : Measure Book) [IsFiniteMeasure F] :
    (((arcs F).prod labTime).restrict onArc).map readTime = exposure F := by
  have := discounted_time
  ext T m
  have j := (readTime_meas m).inter onArc_meas
  have k := m.inter forward_meas
  rw [Measure.map_apply readTime_meas m,Measure.restrict_apply (readTime_meas m),
    Measure.prod_apply_symm j,exposure,Measure.restrict_apply m,
    Measure.prod_apply_symm k,lintegral_withDensity_eq_lintegral_mul _ survival_meas
      (measurable_measure_prodMk_right k)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
  let S := (fun z => (z,t)) ⁻¹' T
  have l : MeasurableSet S := measurable_prodMk_right m
  have e := congrArg (fun ν : Measure Enlarged => ν S) (running_map F (t:=t) ⟨h.1.le,h.2⟩)
  change ((arcs F).restrict (running t)).map Prod.fst S = _ at e
  rw [Measure.map_apply measurable_fst l,Measure.restrict_apply (measurable_fst l),
    smul_apply,Measure.restrict_apply l,smul_eq_mul] at e
  exact e

end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
