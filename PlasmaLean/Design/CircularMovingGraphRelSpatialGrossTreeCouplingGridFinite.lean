/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridTransfer

/-! # Simultaneous certificates for every finite set of observation times -/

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

/-- The grid construction supplies both laws on the common ambient
history space, regardless of which finite observations are included. -/
theorem Grid.ledger (p : Grid D y i (schedule F) H K L) (e : first ∈ F) (f : last ∈ F) :
    Ledger D y i F (H.map (readBook F)) (fullSheet F H L) := by
  have v := p.finite
  have h := place_le f (first_le last)
  have u := p.between_finite h
  refine ⟨(p.step 0).regular,e,f,inferInstance,?_,p.read_inside,?_,?_,?_,?_,?_⟩
  · unfold fullSheet sheet
    infer_instance
  · intro a j
    rw [Measure.map_map (measurable_pi_apply _) (readBook_cont F).measurable,← schedule_place j]
    exact p.marginal _
  · rw [fullSheet,p.sheet_second F h,schedule_place e,schedule_place f,instant_first,instant_last]
  · exact fun _ j _ k => p.read_pairs j k
  · exact fun _ j _ k => p.budget f j k
  · exact fun _ j _ k l _ => p.transfer f j k l

/-- Include both end times in every approximation. -/
def ends (F : Finset Stamp) := insert first (insert last F)

/-- Every prescribed finite set of observations is realized by a pair of
laws satisfying all the simultaneous requirements on that set. -/
theorem finite_ledger (d : Regular D) (p : KineticBalance D y i R)
    (b : ∀ v : Space, 0 ≤ y.ν i ‖v‖) (F : Finset Stamp) :
    ∃ P Q, Ledger D y i (ends F) P Q := by
  obtain ⟨H,K,L,v⟩ := grid d p b (schedule_mono (ends F)) (schedule_mem (ends F))
  exact ⟨_,_,v.ledger (by simp [ends]) (by simp [ends])⟩

/-- Each fixed observation is eventually included under refinement. -/
theorem eventually_observed (a : Stamp) : ∀ᶠ F : Finset Stamp in atTop, a ∈ ends F := by
  filter_upwards [eventually_ge_atTop ({a} : Finset Stamp)] with F h
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (h (Finset.mem_singleton_self a)))

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
