/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartClockLaw

/-! # Reading an earlier live phase from any later prefix -/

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

variable {s v u₀ : ℝ} {T : Set Run} {h₀ : Run} {n m : ℕ}

def saved (n : ℕ) (x : Visit) : Arc :=
  if n < x.1.2.1 then x.1.2.2 n else x.2

theorem saved_meas (n : ℕ) : Measurable (saved n) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_fst.snd.fst)
    measurable_fst.snd.snd.eval measurable_snd

theorem saved_eq (r : Arc) (h : Run) (i : m ≤ n) :
    saved m (atVisit r n h) = Join.entry h m := by
  rcases i.lt_or_eq with l|l
  · simp [saved,atVisit,before,l]
  rw [l]
  simp [saved,atVisit,before]

def inspect (t : ℝ) (A : Set State) (x : Visit) :=
  ∃ n ≤ x.1.2.1, t ∈ Ico (start (saved n x)).1 (saved n x).2 ∧
    current t (saved n x).1 ∈ A

theorem inspect_meas (t : ℝ) {A : Set State} (m : MeasurableSet A) :
    MeasurableSet {x | inspect t A x} := by
  unfold inspect
  rw [ofPred_exists]
  apply MeasurableSet.iUnion
  intro n
  have k := saved_meas n
  exact (measurableSet_le measurable_const measurable_fst.snd.fst).inter
    (((measurableSet_le (start_meas.comp k).fst measurable_const).inter
      (measurableSet_lt measurable_const k.snd)).inter (((current_meas t).comp k.fst) m))

theorem inspect_causal (j : t < s) {A : Set State} (m : MeasurableSet A) :
    Observed s {x | inspect t A x} := by
  refine ⟨inspect_meas t m,?_⟩
  intro b z u v i k
  change inspect t A (b,z,u) ↔ inspect t A (b,z,v)
  apply exists_congr
  intro n
  by_cases l : n < b.2.1
  · simp [saved,l]
  simp [saved,l,mem_Ico,j.trans_le i,j.trans_le k,start]

theorem inspect_reads (j : t < s) (r : Arc) (A : Set State) :
    reads r s {h | t ∈ Ico (birth h) (finish h) ∧ phase h t ∈ A}
      {x | inspect t A x} := by
  intro h c n l e
  rw [c.right l] at e
  change (t ∈ Ico (birth h) (finish h) ∧ phase h t ∈ A) ↔ inspect t A (atVisit r n h)
  constructor
  · rintro ⟨k,b⟩
    obtain ⟨m,o⟩ := c.locate k
    have p : m ≤ n := by
      by_contra! v
      exact (j.trans_le e).not_ge ((c.mono v o.1.le).trans o.2.1)
    refine ⟨m,p,?_⟩
    rw [saved_eq r h p,c.left o.1,c.right o.1,← c.phase_live o]
    exact ⟨o.2,b⟩
  rintro ⟨m,(p : m ≤ n),o,b⟩
  have k := p.trans_lt l
  rw [saved_eq r h p,c.left k,c.right k] at o
  have l : Live h t m := ⟨k,o⟩
  rw [saved_eq r h p,← c.phase_live l] at b
  exact ⟨c.when_live l,b⟩
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
