/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointStop

/-! # Two complete Brownian histories at the accepted event -/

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

/-- A reaction selected by its lab time, position, incident momenta and
emission direction, with both histories terminating at that event. -/
abbrev Mark := ℝ × Space × Rel.Kernel.Draw

abbrev Linked := (Mark × Enlarged) × Enlarged

/-- Incident phase selected from the reaction mark. -/
def phaseD (x : Mark) : State := (x.1,x.2.1,x.2.2.1.1)

def phaseT (x : Mark) : State := (x.1,x.2.1,x.2.2.1.2)

/-- The same event law accounts for precisely all preterminal histories
of both reactants. The histories include the Brownian extension. -/
structure Participants (P Q : Measure Book) (m : Measure Mark) (R : Measure Linked) : Prop where
  finite : IsFiniteMeasure R
  events : R.map (fun z => z.1.1) = m
  deuterium : R.map (fun z => z.1.2) = terminated P
  tritium : R.map Prod.snd = terminated Q
  endpoints : ∀ᵐ z ∂R,
    phaseD z.1.1 = exitState z.1.2.1 ∧ phaseT z.1.1 = exitState z.2.1

variable {D W : Set Space} {y : SI.System W} {P Q : Measure Book}
    {B C : Fin 3 → I → Enlarged → ℝ} {m : Measure Mark}

/-- No reweighting of reaction events is needed after conditional
attachment. Each full species SDE remains on its original law. -/
theorem attach (d : Regular D) (p : WeakSDE D y 0 P B) (q : WeakSDE D y 1 Q C)
    (a : m.map phaseD = removed D y 0) (b : m.map phaseT = removed D y 1) :
    ∃ R, Participants P Q m R := by
  have hd : Measurable phaseD := by unfold phaseD; fun_prop
  have ht : Measurable phaseT := by unfold phaseT; fun_prop
  have := p.finite
  have := q.finite
  have p' : IsFiniteMeasure (terminated P) := by unfold terminated; infer_instance
  have q' : IsFiniteMeasure (terminated Q) := by unfold terminated; infer_instance
  have fm : IsFiniteMeasure m := by
    constructor
    have t : m univ = m.map phaseD univ := (Measure.map_apply hd MeasurableSet.univ).symm
    rw [t,a,← terminated_exit d p]
    exact measure_lt_top _ _
  have : StandardBorelSpace Book := inferInstance
  have : StandardBorelSpace Stochastic.WienerTriple := inferInstance
  have : StandardBorelSpace Enlarged := inferInstance
  obtain ⟨R,f,e,j,k,r⟩ := join_pair hd ht (exit_meas.comp measurable_fst)
    (a.trans (terminated_exit d p).symm) (b.trans (terminated_exit d q).symm)
  exact ⟨R,f,e,j,k,r⟩

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
