/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointOffspring

/-! # Observable events persist as the censored end label evolves -/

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

namespace Renewal

variable {D W : Set Space} {y : SI.System W} {i : Fin 4} {F : Measure Book}
    {U : Fin 3 → I → Enlarged → ℝ}

variable {r : State → ℝ} {μ : Measure Piece} {t : ℝ}


variable {s v : I} {A : Set Piece} {p : Proposal} {B : Set Enlarged} {q : ℝ≥0∞}


variable {X : ℝ → Book → ℝ} {j : Fin 3} {u : Transition.Jet State}


theorem past_mono (j : s ≤ v) : past s ≤ past v := by
  have y : @Measurable Piece Enlarged (past v) (enlargedPast s) Prod.fst :=
    (parent v).mono le_rfl (enlargedPast.mono j)
  have a : Measurable[past v] (fun z : Piece => min z.2.2 s.val) := by
    have e : (fun z : Piece => min z.2.2 s.val) = fun z => min (min z.2.2 v.val) s.val := by
      funext z
      rw [min_assoc,min_eq_right (show s.val ≤ v.val from j)]
    rw [e]
    exact (censored v).min measurable_const
  exact (y.prodMk ((start_meas v).prodMk a)).comap_le

theorem Seen.mono (a : Seen s A) (j : s ≤ v) : Seen v A :=
  ⟨past_mono j _ a.knows,fun z h => (a.begun z h).trans j⟩

theorem Seen.retained (a : Seen s A) (m : Measurable r) (k : 0 ≤ p.1) (l : p.1 ≤ s.val) :
    Seen s (A ∩ (Prod.mk p ⁻¹' accepts r)ᶜ) :=
  ⟨a.knows.inter (prior_trial m k l).compl,fun z h => a.begun z h.1⟩

theorem Seen.selected (a : Seen s A) (m : Measurable r) (j : p.1 = s.val) :
    Seen s (A ∩ Prod.mk p ⁻¹' accepts r) :=
  ⟨a.knows.inter (prior_trial m (j.symm ▸ s.property.1) j.le),fun z h => a.begun z h.1⟩

/-- Increments stopped at the segment's right endpoint. -/
def changeOn (X : ℝ → Book → ℝ) (s v : I) (z : Piece) :=
  X (min v.val z.2.2) z.1.1 - X (min s.val z.2.2) z.1.1

/-- The stopped increments integrate to zero after restriction to every
observable event for the launched pieces. -/
def Centered (μ : Measure Piece) (X : ℝ → Book → ℝ) :=
  ∀ s v : I, s ≤ v → ∀ A, Seen s A → (∫ z in A, changeOn X s v z ∂μ) = 0

end Renewal
end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
