/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartVisitLaw

/-! # Strictly ordered conversion histories and their physical endpoints -/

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

def knot (h : Run) (n : ℕ) := (Join.anchor state h n).1
def birth (h : Run) := (Join.origin h).1
def finish (h : Run) := h.1.1

theorem knot_meas (n : ℕ) : Measurable (fun h => knot h n) :=
  (Join.anchor_meas state_meas n).fst

theorem birth_meas : Measurable birth := Join.origin_meas.fst
theorem finish_meas : Measurable finish := measurable_fst.fst

structure Coherent (h : Run) : Prop where
  nonempty : 0 < Join.length h
  linked : Join.Linked start state h
  stamps : ∀ n < Join.length h, (start (Join.entry h n)).1 ∈ Ioo (0:ℝ) 10 ∧
    (start (Join.entry h n)).1 < (Join.entry h n).2 ∧
    (Join.entry h n).2 ≤ 10 ∧ (state (Join.entry h n)).1 = (Join.entry h n).2

theorem Chain.coherent [IsMarkovKernel K] (c : Chain F a J r K Q)
    (p : Uniformized D y i a F U) :
    ∀ᵐ h ∂Join.done state K Q, Coherent h := by
  have e : ∀ᵐ x ∂arcs F, (start x).1 ∈ Ioo (0:ℝ) 10 ∧
      (start x).1 < x.2 ∧ x.2 ≤ 10 ∧ (state x).1 = x.2 := by
    filter_upwards [arcs_valid p.toCohort,p.strict_forward] with x j k
    exact ⟨j.1,k.trans_eq j.2.2.2,j.2.2⟩
  filter_upwards [c.positive,c.linked,c.joined.occurs e] with h j k l
  exact ⟨j,k,l⟩

theorem Coherent.left (h : Coherent h₀) (l : n < Join.length h₀) :
    (start (Join.entry h₀ n)).1 = knot h₀ n := congrArg Prod.fst (h.linked.1 n l)

theorem Coherent.right (h : Coherent h₀) (l : n < Join.length h₀) :
    (Join.entry h₀ n).2 = knot h₀ (n+1) := (h.stamps n l).2.2.2.symm

theorem Coherent.inc (h : Coherent h₀) (l : n < Join.length h₀) :
    knot h₀ n < knot h₀ (n+1) := by
  rw [← h.left l,← h.right l]
  exact (h.stamps n l).2.1

theorem Coherent.mono (h : Coherent h₀) (i : n ≤ m) (l : m ≤ Join.length h₀) :
    knot h₀ n ≤ knot h₀ m := by
  induction i with
  | refl => exact le_rfl
  | @step m _ ih => exact (ih (Nat.le_of_succ_le l)).trans (h.inc l).le

theorem Coherent.end_time (h : Coherent h₀) :
    finish h₀ = knot h₀ (Join.length h₀) :=
  congrArg Prod.fst (h.linked.2 _ rfl)

theorem Coherent.last_stamp (h : Coherent h₀) (r : Arc) :
    (atEnd r h₀).2.2 = finish h₀ := by
  have j := h.nonempty
  change (Join.entry h₀ (Join.length h₀ - 1)).2 = _
  rw [h.right (by omega),Nat.sub_add_cancel j,h.end_time]

theorem Coherent.interval (h : Coherent h₀) :
    0 < birth h₀ ∧ birth h₀ < finish h₀ ∧ finish h₀ ≤ 10 := by
  have l := h.nonempty
  have r : Join.length h₀ - 1 < Join.length h₀ := by omega
  rw [h.end_time]
  refine ⟨?_,(h.inc l).trans_le (h.mono l le_rfl),?_⟩
  · change 0 < knot h₀ 0
    rw [← h.left l]
    exact (h.stamps 0 l).1.1
  have e := h.right r
  rw [Nat.sub_add_cancel l] at e
  exact e.symm.trans_le (h.stamps _ r).2.2.1
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
