/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointCurrent

/-! # Observable past of a first child does not disclose a future split -/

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


/-- A rejected proposal keeps the original piece. -/
def headTrial (r : State → ℝ) (A : Set Piece) :=
  (Prod.snd ⁻¹' A ∩ (accepts r)ᶜ) ∪ (earlier ⁻¹' A ∩ accepts r)

/-- Only an accepted proposal produces a second piece. -/
def tailTrial (r : State → ℝ) (A : Set Piece) := later ⁻¹' A ∩ accepts r

theorem head_meas (m : Measurable r) (a : MeasurableSet A) :
    MeasurableSet (headTrial r A) :=
  ((measurable_snd a).inter (accepts_meas m).compl).union
    ((earlier_meas a).inter (accepts_meas m))

theorem tail_meas (m : Measurable r) (a : MeasurableSet A) :
    MeasurableSet (tailTrial r A) :=
  (later_meas a).inter (accepts_meas m)

theorem Seen.head_future (h : Seen s A) (k : s.val < p.1) :
    Prod.mk p ⁻¹' headTrial r A = A := by
  ext z
  by_cases e : (p,z) ∈ accepts r
  · have a : reveal s (earlier (p,z)) = reveal s z := by
      have l : s.val ≤ z.2.2 := k.le.trans e.1.2
      simp [reveal,earlier,min_eq_right k.le,min_eq_right l]
    simp [headTrial,e,h.saturated a]
  simp [headTrial,e]

theorem Seen.head (h : Seen s A) (m : Measurable r) (j : 0 ≤ p.1) :
    Seen s (Prod.mk p ⁻¹' headTrial r A) := by
  rcases le_or_gt p.1 s.val with k | k
  · have e := prior_trial m j k
    refine ⟨(h.knows.inter e.compl).union ((h.early p).inter e),?_⟩
    rintro z (hz | hz)
    · exact h.begun z hz.1
    exact h.begun (earlier (p,z)) hz.1
  rwa [h.head_future k]

theorem Seen.tail (h : Seen s A) (m : Measurable r) (j : 0 ≤ p.1) :
    Seen s (Prod.mk p ⁻¹' tailTrial r A) := by
  rcases le_or_gt p.1 s.val with k | k
  · refine ⟨(h.late p).inter (prior_trial m j k),fun _ hz => ?_⟩
    exact hz.2.1.1.trans k
  have e : Prod.mk p ⁻¹' tailTrial r A = ∅ := by
    apply eq_empty_of_forall_notMem
    exact fun z hz => k.not_ge (h.begun (later (p,z)) hz.1)
  rw [e]
  exact ⟨@MeasurableSet.empty Piece (past s),fun _ z => z.elim⟩

end Renewal
end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
