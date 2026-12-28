/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridDynkin

/-! # Finite schedules inside the dense pulse clock -/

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

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {τ : ℕ → ℝ} {H : Measure (ℕ → State)} {K L : ℕ → Kernel State State}
    {n m : ℕ} {u : Transition.Jet State}

/-- Rational observation times, including the ends of the pulse. -/
abbrev Stamp := {q : ℚ // (q : ℝ) ∈ I}

/-- Laboratory time of an observation. -/
def instant (a : Stamp) : ℝ := (a.val : ℝ)

/-- Initial observation. -/
def first : Stamp := ⟨0,by norm_num [I]⟩

/-- Final observation. -/
def last : Stamp := ⟨10,by norm_num [I]⟩

@[simp] theorem instant_first : instant first = 0 := Rat.cast_zero
@[simp] theorem instant_last : instant last = 10 := by norm_num [instant,last]

/-- Order on observation labels agrees with SI time. -/
theorem instant_le {a b : Stamp} : instant a ≤ instant b ↔ a ≤ b := Rat.cast_le

/-- Dense observation histories, including any waiting and stopped phases. -/
abbrev Book := Stamp → State

/-- A marked history contains an additional time and phase state. -/
abbrev Marked := Book × State

variable {F : Finset Stamp} {a b c : Stamp}

/-- List the observations, repeating the final time indefinitely. -/
def schedule (F : Finset Stamp) (n : ℕ) : ℝ :=
  if h : n < F.card then instant ((F.orderIsoOfFin rfl) ⟨n,h⟩).val else 10

/-- Labels outside a finite schedule use the first available observation.
In particular no earlier label is filled by a later observation
when the end of the observed past is included in the schedule. -/
def place (F : Finset Stamp) (a : Stamp) : ℕ :=
  if h : a ∈ F then ((F.orderIsoOfFin rfl).symm ⟨a,h⟩).val else 0

/-- All observations lie inside the pulse. -/
theorem schedule_mem (F : Finset Stamp) (n : ℕ) : schedule F n ∈ I := by
  unfold schedule
  split
  · exact (Subtype.property (_ : Stamp))
  · norm_num [I]

/-- Observations are read in chronological order. -/
theorem schedule_mono (F : Finset Stamp) : Monotone (schedule F) := by
  intro n m h
  by_cases e : m < F.card
  · rw [schedule,dite_eq_left (h.trans_lt e),schedule,dite_eq_left e]
    exact instant_le.mpr ((F.orderIsoOfFin rfl).monotone (show (⟨n,h.trans_lt e⟩ : Fin F.card)
      ≤ ⟨m,e⟩ from h))
  rw [show schedule F m = 10 from dite_eq_right e]
  exact (schedule_mem F n).2

/-- The listed time of a scheduled observation is exact. -/
theorem schedule_place (h : a ∈ F) : schedule F (place F a) = instant a := by
  rw [place,dite_eq_left h,schedule,dite_eq_left ((F.orderIsoOfFin rfl).symm ⟨a,h⟩).isLt]
  simp

/-- Events through a scheduled time use only the available past. -/
theorem place_le (j : b ∈ F) (h : a ≤ b) : place F a ≤ place F b := by
  by_cases k : a ∈ F
  · rw [place,dite_eq_left k,place,dite_eq_left j]
    exact (F.orderIsoOfFin rfl).symm.monotone (show (⟨a,k⟩ : ↥F) ≤ ⟨b,j⟩ from h)
  rw [place,dite_eq_right k]
  exact Nat.zero_le _

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
