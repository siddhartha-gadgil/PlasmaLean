/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartVisitHazard

/-! # Predictable increments over all visits of a completed trajectory -/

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

theorem Uniformized.stops_le (p : Uniformized D y i a F U) :
    stops F a ≤ arcs F := by
  rw [p.split,add_right_comm]
  exact Join.left_le _ _

theorem paired_snd [SFinite μ] (r : Arc) (G : Kernel State Run) [IsMarkovKernel G] :
    (paired r G μ).map Prod.snd = μ := by
  rw [paired,Measure.map_map measurable_snd (filing_meas r)]
  exact Measure.fst_compProd _ _

theorem Uniformized.early_events (p : Uniformized D y i a F U)
    (r : Arc) (G : Kernel State Run) [IsMarkovKernel G]
    (e : MeasurableSet E) (v : ∀ z ∈ E, z.2.2 < 10) :
    paired r G (stops F a) E = paired r G (acts F a) E := by
  have := p.sde.finite
  have := isFiniteMeasure_of_le _ p.stops_le
  have := isFiniteMeasure_of_le _ (acts_le F p.rate p.bounds)
  rw [paired_apply _ _ e,paired_apply _ _ e,stops,lintegral_add_measure]
  suffices k : (∫⁻ x, chance r G E x ∂terminal F) = 0 by
    exact (congrArg (_ + ·) k).trans (add_zero _)
  apply (lintegral_eq_zero_iff (chance_meas r G e)).mpr
  filter_upwards [terminal_time F] with x h
  have k : (fun z => filing r (x,z)) ⁻¹' E = ∅ := by
    ext z
    exact iff_false_intro fun w => (v (filing r (x,z)) w).ne h
  change chance r G E x = 0
  rw [chance,k,measure_empty]

theorem Chain.final_arc [IsMarkovKernel K] (c : Chain F a J r K Q)
    (p : Uniformized D y i a F U) :
    (Join.done state K Q).map (Prod.snd ∘ atEnd r) = stops F a := by
  have := p.sde.finite
  have := isFiniteMeasure_of_le _ p.stops_le
  obtain ⟨G,k,_,l⟩ := c.factor
  rw [← Measure.map_map measurable_snd (end_meas r),l,paired_snd]

/-- The event is a physical conversion precisely when the final
excursion ends before ten. The right hand side averages over all
actual visits on the same completed trajectories. -/
theorem Chain.visit_compensator [IsMarkovKernel K] (c : Chain F a J r K Q)
    (p : Uniformized D y i a F U) {s v : ℝ} (e : Observed s E) (h : v ≤ 10) :
    (Join.done state K Q).map (atEnd r) (E ∩ visitWindow s v) =
      ∫⁻ x in E, risk a s v x.2 ∂Restart.readings r (Join.done state K Q) := by
  have := p.sde.finite
  have := isFiniteMeasure_of_le _ (acts_le F p.rate p.bounds)
  obtain ⟨G,k,j,l⟩ := c.factor
  rw [j,l,p.early_events r G (e.meas.inter (visitWindow_meas s v))
    (fun _ b => b.2.2.trans_le h)]
  exact paired_compensator p.rate r G e v
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
