/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridAllTimes

/-! # Birth and removal phase distributions on the same trajectory law -/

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
variable {g : State → ℝ} {z : Book} {v w : I}

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

/-- The initial history label consists precisely of initial particles
and the positive phase source accumulated over the pulse. -/
theorem entries :
    P.map (fun z => z first) = sample D y i 0 + weight (box D y i 0 10) (signed y i) := by
  rw [p.marginal first (mem_univ _),instant_first]
  simp [snapshot,passive,weight,box]

/-- The last label contains all surviving particles and the actual
removal distribution from the negative phase source. -/
theorem removals :
    P.map (fun z => z last) = sample D y i 10 + weight (box D y i 0 10) (-signed y i) := by
  rw [p.marginal last (mem_univ _),instant_last]
  simp [snapshot,passive,weight,box]

/-- A particle is active exactly on its clipped lifetime. This is a
single event of full trajectory measure for all real times. -/
theorem active_iff : ∀ᵐ z ∂P, ∀ t ∈ I,
    (travel z t).1 = t ↔ t ∈ Icc (z first).1 (z last).1 := by
  filter_upwards [p.real_support,p.ordered] with z h j
  intro t l
  rw [h.2.2 t l]
  have v := (j first last (first_le last)).1.1
  constructor
  · intro e
    exact ⟨(le_max_left _ _).trans e.le,
      e.symm.le.trans (max_le v (min_le_right _ _))⟩
  intro e
  rw [min_eq_left e.2,max_eq_right e.1]

/-- Restricting the histories to those active at t and then evaluating
the reconstructed phase gives exactly the measured species sample. -/
theorem alive_sample (r : KineticBalance D y i R) (h : t ∈ I) :
    (P.restrict {z | t ∈ Icc (z first).1 (z last).1}).map (fun z => travel z t) =
      sample D y i t := by
  have m : Measurable (fun z : Book => travel z t) := recovered_meas.comp measurable_prodMk_right
  rw [← p.real_active r h,Measure.restrict_map m (measurableSet_eq_fun measurable_fst measurable_const)]
  congr 1
  apply Measure.restrict_congr_set
  filter_upwards [p.active_iff] with z k
  exact (k _ h).symm

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
