/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridObserved

/-! # An adapted total compensation by the actual time integral -/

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
variable {F : Finset Stamp} {a b c : Stamp} {P : Measure Book} {Q : Measure Marked}

/-- Accumulated drift through the specified observation, computed on
the stopped record so that adaptedness holds everywhere. -/
def accrual (g : State → ℝ) (a : Stamp) (z : Book) :=
  along g 0 (instant a) (through a z)

/-- The compensated scalar observation at a rational pulse instant. -/
def corrected (u : Transition.Jet State) (a : Stamp) (z : Book) :=
  u.1 (z a) - accrual u.2.1 a z

/-- Clipped clocks give precisely the same time window in the stopped
and complete histories. -/
theorem stopped_window (a : Stamp) {z : Book}
    (h : (z a).1 = max (z first).1 (min (instant a) (z last).1)) :
    Ioc 0 (instant a) ∩ lived (through a z) = Ioc 0 (instant a) ∩ lived z := by
  unfold lived through
  rw [min_eq_left (first_le a),min_eq_right (le_last a),h]
  ext t
  simp only [mem_inter_iff,mem_Ioc,le_max_iff,le_min_iff]
  constructor
  · rintro ⟨j,k,l|l⟩
    · exact (k.not_ge l).elim
    exact ⟨j,k,l.2⟩
  rintro ⟨j,k,l⟩
  exact ⟨j,k,Or.inr ⟨j.2,l⟩⟩

variable {w : Book → ℝ} {C : ℝ}

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

/-- The filtration-adapted compensation is exactly the actual drift
over the observed time interval, almost surely. -/
theorem accrual_eq (g : State → ℝ) (a : Stamp) :
    accrual g a =ᵐ[P] along g 0 (instant a) := by
  filter_upwards [p.lifetimes] with z h
  rw [accrual,along,along,stopped_window a (h a)]
  apply setIntegral_congr_fun (measurableSet_Ioc.inter
    (show MeasurableSet (lived z) from measurableSet_Ioc))
  intro t j
  exact congrArg g (travel_through z j.1.1.le j.1.2)

/-- The kinetic reward with cumulative compensation is adapted to the
full phase observations and has access to no future measured data. -/
theorem corrected_adapted (g : u ∈ tests y i) : StronglyAdapted observed (corrected u) := by
  intro a
  have h := p.regularity g
  exact ((h.1.measurable.comp (current_known a)).stronglyMeasurable).sub
    (((along_meas h.2.1 0 (instant a)).comp (through_known a)).stronglyMeasurable)

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
