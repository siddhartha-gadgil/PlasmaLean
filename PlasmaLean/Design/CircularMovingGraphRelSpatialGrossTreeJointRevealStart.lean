/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointCausal

/-! # Observing the start state of a launched alpha segment -/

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


open Stochastic

namespace Launch

variable {Y : Type} [m : MeasurableSpace Y]
    {K : Kernel State Y} [IsMarkovKernel K] {t v : I} {μ : Measure Piece}
    {f : Piece → ℝ} {E : Set (Y × Piece)} {Q : Measure (Y × Piece)}


def begun (t : I) := {z : Piece | z.2.1 ∈ Icc 0 t.val}

theorem begun_seen (t : I) : Seen t (begun t) :=
  ⟨(start_meas t) measurableSet_Icc,fun _ h => h.2⟩

/-- Drop the future rational observations, filling with zeros. -/
def priorBook (t : I) (z : Piece) : Book :=
  fun a => if instant a ≤ t.val then z.1.1 a else 0

theorem priorBook_meas (t : I) : Measurable[Renewal.past t] (priorBook t) := by
  let : MeasurableSpace Piece := Renewal.past t
  apply Measurable.of_eval
  intro a
  by_cases h : instant a ≤ t.val
  · simp only [priorBook,h]
    have b : @Measurable Enlarged Book (enlargedPast t) (available t) Prod.fst :=
      @measurable_fst _ _ (available t) (triplePast t)
    exact ((current_known a).mono (observed_le h) le_rfl).comp (b.comp (parent t))
  simp only [priorBook,h]
  exact measurable_const

def previousPhase (t : I) (z : Piece) := travel (priorBook t z) z.2.1

theorem previousPhase_meas (t : I) : Measurable[Renewal.past t] (previousPhase t) :=
  recovered_meas.comp ((priorBook_meas t).prodMk (start_meas t))

theorem previousPhase_eq {z : Piece} (h : z ∈ begun t) :
    previousPhase t z = Renewal.launch z := by
  have e (n : ℕ) : readout n (priorBook t z,z.2.1) = readout n (z.1.1,z.2.1) := by
    change (if instant (preceding n z.2.1) ≤ t.val then z.1.1 (preceding n z.2.1) else 0) = _
    rw [ite_eq_left ((preceding_le n h.1).trans h.2)]
    rfl
  unfold previousPhase Renewal.launch travel recovered
  simp_rw [e]

/-- The other histories are known at launch. Only the past of the
fast segment with its censored endpoint is visible at time t. -/
structure Knows (t : I) (E : Set (Y × Piece)) : Prop where
  meas : MeasurableSet[m.prod (Renewal.past t)] E
  active : ∀ z ∈ E, z.2 ∈ begun t

theorem Knows.full (h : Knows t E) : MeasurableSet E :=
  MeasurableSpace.prod_mono le_rfl (past_le t) _ h.meas

end Launch

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
