/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartDecisions

/-! # Disintegrating the marked law at the common entry phase -/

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

/-- The mark is fixed before disintegration. Splitting only the endpoint
measure would not determine the mark conditional on the path. -/
structure Chain (F : Measure Book) (a : State → ℝ) (J : Measure State)
    (r : Arc) (K : Choice) (Q : Measure Run) : Prop
    extends Join.Process (arcs F) start state J (lastPhase F a) (returned F a) r K Q where
  marked : ((J + returned F a) ⊗ₘ K).snd = decisions F a

theorem Uniformized.chain (p : Uniformized D y i a F U)
    (l : (arcs F).map start = J + returned F a) (r : Arc) :
    ∃ (K : Choice) (Q : Measure Run), IsMarkovKernel K ∧ Chain F a J r K Q := by
  have := p.sde.finite
  have := p.choices_finite
  have : IsFiniteMeasure (J + returned F a) := l ▸ inferInstance
  have : IsFiniteMeasure J := isFiniteMeasure_of_le _ (Join.left_le J (returned F a))
  have : IsFiniteMeasure (returned F a) := isFiniteMeasure_of_le _ (Join.right_le J (returned F a))
  have : StandardBorelSpace Book := inferInstance
  have : StandardBorelSpace WienerTriple := inferInstance
  have : StandardBorelSpace Enlarged := inferInstance
  have : StandardBorelSpace Arc := inferInstance
  have : Nonempty Arc := ⟨r⟩
  have j : Measurable (start ∘ (Prod.fst : Arc × Bool → _)) := start_meas.comp measurable_fst
  have q : (decisions F a).map (start ∘ Prod.fst) = J + returned F a := by
    rw [← Measure.map_map start_meas measurable_fst,← Measure.fst,p.project,l]
  obtain ⟨K,k,t⟩ := Join.fibres (μ:=decisions F a) j
  rw [q] at t
  have g := Join.graph j (decisions F a)
  rw [← t] at g
  have n : ((J + returned F a) ⊗ₘ K).snd = decisions F a := by
    rw [t]
    exact (Measure.snd_map_prodMk j measurable_id).trans Measure.map_id
  have h : Join.Stage (arcs F) start state J (lastPhase F a) (returned F a) K := by
    refine ⟨start_meas,state_meas,g,n ▸ p.project,?_,?_⟩
    · rw [Join.step,n,decisions,Join.marked_more]
      rfl
    rw [Join.terminal,n,decisions,Join.marked_last]
    rfl
  exact ⟨K,_,k,⟨h,h.pool_finite r measurable_fst p.strict_forward,
    h.pool_current r measurable_fst p.strict_forward,rfl⟩,n⟩

variable [IsMarkovKernel K]

theorem Chain.drawn (c : Chain F a J r K Q) :
    (Join.draw K Q).snd = decisions F a := by
  have := c.finite
  rw [Join.draw_segment,c.current,c.marked]

theorem Chain.joined (c : Chain F a J r K Q) :
    Join.Joined (arcs F) start state J (lastPhase F a) (Join.done state K Q) :=
  let _ := c.finite
  ⟨inferInstance,c.first,c.last,c.positive,c.linked,c.visits⟩
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
