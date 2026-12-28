/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridAlong

/-! # The natural filtration of the dense phase history -/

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

/-- The natural filtration of all rational phase observations. -/
abbrev observed : Filtration Stamp (MeasurableSpace.pi (X:=fun _ : Stamp => State)) :=
  Filtration.piLE (X:=fun _ => State)

/-- Restrict a record to the indices read through time a. -/
def prefixAt (a : Stamp) : Book → Iic a → State := Preorder.restrictLe (π:=fun _ => State) a

/-- The canonical filtration exactly records the available prefix. -/
theorem observed_eq (a : Stamp) : observed a = MeasurableSpace.comap (prefixAt a)
    (MeasurableSpace.pi (X:=fun _ : Iic a => State)) := rfl

/-- The prefix is determined by the available observations. -/
theorem prefix_known (a : Stamp) : Measurable[observed a] (prefixAt a) :=
  Measurable.of_comap_le le_rfl

/-- A single current observation is already available. -/
theorem current_known (a : Stamp) : Measurable[observed a] (fun z : Book => z a) := by
  have m : Measurable (fun x : Iic a → State => x ⟨a,mem_Iic.mpr le_rfl⟩) :=
    measurable_pi_apply (⟨a,mem_Iic.mpr le_rfl⟩ : Iic a)
  exact m.comp (prefix_known a)

/-- Stopping the record makes it measurable in the observed filtration. -/
theorem through_known (a : Stamp) : Measurable[observed a] (through a) := by
  let e : (Iic a → State) → Book := fun z b => z ⟨min b a,min_le_right b a⟩
  have h : Measurable e := Measurable.of_eval
    (fun b => measurable_pi_apply (⟨min b a,min_le_right b a⟩ : Iic a))
  exact h.comp (prefix_known a)

/-- Every observed event is Borel and unchanged by stopping the record. -/
theorem event_known {V : Set Book} (m : MeasurableSet[observed a] V) :
    MeasurableSet V ∧ ∀ z, through a z ∈ V ↔ z ∈ V := by
  refine ⟨observed.le a _ m,?_⟩
  rw [observed_eq] at m
  obtain ⟨U,_,rfl⟩ := m
  intro z
  have e : prefixAt a (through a z) = prefixAt a z := by
    funext t
    change z (min t.val a) = z t.val
    rw [min_eq_left t.property]
  simp only [mem_preimage,e]

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
