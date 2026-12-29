/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartOrder

/-! # A filtration of finite histories hiding future clock rings -/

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

/-- Before the clock at the current visit is revealed, an event must
be readable from that visit and its prefix. This criterion is imposed
at every later visit as well. It makes unobserved extensions irrelevant. -/
def reads (r : Arc) (s : ℝ) (T : Set Run) (E : Set Visit) : Prop :=
  ∀ h : Run, Coherent h → ∀ n < Join.length h, s ≤ (Join.entry h n).2 →
    (h ∈ T ↔ atVisit r n h ∈ E)

@[instance_reducible] def visible (r : Arc) (s : ℝ) : MeasurableSpace Run where
  MeasurableSet' T := MeasurableSet T ∧ ∃ E, Observed s E ∧ reads r s T E
  measurableSet_empty := ⟨MeasurableSet.empty,∅,⟨MeasurableSet.empty,fun _ _ _ _ _ _ => Iff.rfl⟩,
    fun _ _ _ _ _ => Iff.rfl⟩
  measurableSet_compl _ h := by
    obtain ⟨m,E,e,k⟩ := h
    exact ⟨m.compl,Eᶜ,⟨e.meas.compl,fun b z t v a d => not_congr (e.causal b z t v a d)⟩,
      fun h c n l j => not_congr (k h c n l j)⟩
  measurableSet_iUnion f h := by
    choose E e k using fun n => (h n).2
    refine ⟨MeasurableSet.iUnion fun n => (h n).1,⋃ n, E n,
      ⟨MeasurableSet.iUnion fun n => (e n).meas,?_⟩,?_⟩
    · intro b z t v a d
      simp only [mem_iUnion]
      exact exists_congr fun n => (e n).causal b z t v a d
    intro h c n l j
    simp only [mem_iUnion]
    exact exists_congr fun i => k i h c n l j

/-- The convention is left continuous at a clock ring. The filtration
is large enough even to allow uncut paths in current visits. -/
def clockHistory (r : Arc) : Filtration ℝ (inferInstance : MeasurableSpace Run) where
  seq := visible r
  mono' s v i _ h := by
    obtain ⟨m,E,e,k⟩ := h
    exact ⟨m,E,⟨e.meas,fun b z t w j l => e.causal b z t w (i.trans j) (i.trans l)⟩,
      fun h c n a j => k h c n a (i.trans j)⟩
  le' _ _ h := h.1

theorem clock_initial (s : ℝ) (r : Arc) :
    Measurable[clockHistory r s] (Join.origin (Z:=State) (Y:=Arc)) := by
  intro V m
  exact ⟨Join.origin_meas m, (fun x : Visit => x.1.1) ⁻¹' V,
    ⟨measurable_fst.fst m,fun _ _ _ _ _ _ => Iff.rfl⟩,fun _ _ _ _ _ => Iff.rfl⟩

theorem clock_ended (s : ℝ) (r : Arc) :
    MeasurableSet[clockHistory r s] {h | finish h < s} := by
  refine ⟨measurableSet_lt finish_meas measurable_const,∅,
    ⟨MeasurableSet.empty,fun _ _ _ _ _ _ => Iff.rfl⟩,?_⟩
  intro h c n l j
  rw [c.right l] at j
  have z := (j.trans (c.mono l le_rfl)).trans_eq c.end_time.symm
  exact iff_false_intro z.not_gt
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
