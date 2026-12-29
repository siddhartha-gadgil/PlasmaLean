/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartRisk

/-! # The conditional hazard with the entire earlier history attached -/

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


open Gross
set_option synthInstance.maxSize 256


variable {K : Choice} {Q : Measure Run} {J : Measure State} {r : Arc}

variable {G : Kernel State Run} [IsMarkovKernel G] {μ : Measure Arc} {E : Set Visit}

def visitWindow (s v : ℝ) : Set Visit := Prod.snd ⁻¹' window s v

theorem visitWindow_meas (s v : ℝ) : MeasurableSet (visitWindow s v) :=
  measurable_snd (window_meas s v)

theorem Observed.chance_time {s v u : ℝ} (e : Observed s E) (r : Arc)
    (G : Kernel State Run) (x : Arc) (h : x ∈ running u) :
    chance r G (E ∩ visitWindow s v) (x.1,u) =
      (Ico s v).indicator (fun _ => chance r G E x) u := by
  let W := (fun z => filing r ((x.1,u),z)) ⁻¹' (E ∩ visitWindow s v)
  change G (start x) W = _
  by_cases j : u ∈ Ico s v
  · have l : W = (fun z => filing r (x,z)) ⁻¹' E := by
      ext z
      exact (and_iff_left j).trans (e.causal _ x.1 u x.2 j.1 (j.1.trans h.2))
    rw [l,indicator_of_mem j]
    rfl
  have k : W = ∅ := by
    ext z
    exact iff_false_intro fun m => j m.2
  rw [k,measure_empty,indicator_of_notMem j]

theorem paired_compensator [IsFiniteMeasure F] [SFinite (acts F a)]
    (m : Measurable a) (r : Arc) (G : Kernel State Run) [IsMarkovKernel G]
    {s : ℝ} (e : Observed s E) (v : ℝ) :
    paired r G (acts F a) (E ∩ visitWindow s v) =
      ∫⁻ z in E, risk a s v z.2 ∂paired r G (arcs F) := by
  have l := e.meas.inter (visitWindow_meas s v)
  rw [paired_apply r G l,paired_integral r G e.meas (risk_meas m s v)]
  change (∫⁻ x, chance r G (E ∩ visitWindow s v) x ∂acts F a) = _
  rw [event_integral F m (chance_meas r G l)]
  apply lintegral_congr
  intro x
  have j : Measurable (atRisk a x) := (atRisk_meas m).comp measurable_prodMk_left
  rw [risk,← lintegral_mul_const _ j,← lintegral_indicator measurableSet_Ico]
  apply lintegral_congr
  intro u
  by_cases h : x ∈ running u
  · rw [e.chance_time r G x h]
    by_cases i : u ∈ Ico s v <;> simp [i]
  by_cases i : u ∈ Ico s v <;> simp [i,atRisk,h]
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
