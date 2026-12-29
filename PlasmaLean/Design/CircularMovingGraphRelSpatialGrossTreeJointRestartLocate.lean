/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartPhysical

/-! # Unique location of a live particle on a completed history -/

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

def Live (h : Run) (t : ℝ) (n : ℕ) :=
  n < Join.length h ∧ t ∈ Ico (knot h n) (knot h (n+1))

theorem Coherent.locate (c : Coherent h₀) (j : t ∈ Ico (birth h₀) (finish h₀)) :
    ∃ n, Live h₀ t n := by
  have b := Nat.sub_add_cancel c.nonempty
  have e : ∃ n, t < knot h₀ (n+1) :=
    ⟨Join.length h₀ - 1,by rw [b,← c.end_time]; exact j.2⟩
  have k : Nat.find e < Join.length h₀ :=
    lt_of_le_of_lt (Nat.find_min' e (m:=Join.length h₀ - 1)
      (by rw [b,← c.end_time]; exact j.2)) (Nat.sub_lt c.nonempty Nat.one_pos)
  refine ⟨Nat.find e,k,?_,Nat.find_spec e⟩
  cases f : Nat.find e with
  | zero => exact j.1
  | succ n => exact le_of_not_gt (Nat.find_min e (m:=n) (by rw [f]; exact Nat.lt_succ_self _))

theorem Coherent.when_live (c : Coherent h₀) (l : Live h₀ t n) :
    t ∈ Ico (birth h₀) (finish h₀) := by
  rw [c.end_time]
  exact ⟨(c.mono (Nat.zero_le n) l.1.le).trans l.2.1,l.2.2.trans_le (c.mono l.1 le_rfl)⟩

theorem Coherent.order_live (c : Coherent h₀) (l : Live h₀ t n) (j : Live h₀ t m) :
    n ≤ m := by
  by_contra! h
  exact j.2.2.not_ge ((c.mono h l.1.le).trans l.2.1)

theorem Coherent.unique (c : Coherent h₀) (l : Live h₀ t n) (j : Live h₀ t m) :
    n = m := le_antisymm (c.order_live l j) (c.order_live j l)

def matchAt (n : ℕ) (p : Run × ℝ) := Live p.1 p.2 n ∨ n = Join.length p.1

theorem live_meas (n : ℕ) : MeasurableSet {p : Run × ℝ | Live p.1 p.2 n} :=
  (measurable_fst (Join.available_meas n)).inter
    ((measurableSet_le ((knot_meas n).comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd ((knot_meas (n+1)).comp measurable_fst)))

theorem matchAt_meas (n : ℕ) : MeasurableSet {p | matchAt n p} :=
  (live_meas n).union (measurableSet_eq_fun measurable_const
    (Join.length_meas.comp measurable_fst))

theorem has_match (p : Run × ℝ) : ∃ n, matchAt n p := ⟨Join.length p.1,Or.inr rfl⟩

open Classical in
def locateAt (p : Run × ℝ) := Nat.find (has_match p)

theorem locateAt_meas : Measurable locateAt := by
  classical
  exact Measurable.find (f:=fun n _ => n) (fun _ => measurable_const) matchAt_meas has_match

theorem Coherent.locate_eq (c : Coherent h₀) (l : Live h₀ t n) : locateAt (h₀,t) = n := by
  classical
  have j : matchAt (locateAt (h₀,t)) (h₀,t) := Nat.find_spec (has_match (h₀,t))
  rcases j with h|h
  · exact c.unique h l
  have k : locateAt (h₀,t) ≤ n := Nat.find_min' (has_match (h₀,t)) (Or.inl l)
  exact False.elim (l.1.not_ge (h ▸ k))
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
