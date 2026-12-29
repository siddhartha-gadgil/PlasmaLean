/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointPredict

/-! # The initial segment leaks no information about an upcoming removal -/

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


def startReading (s : I) (z : Enlarged) : Piece :=
  (z,(travel z.1 0).1,(travel z.1 s.val).1)

theorem startReading_meas (s : I) :
    @Measurable _ _ (enlargedPast s) ((enlargedPast s).prod inferInstance) (startReading s) := by
  let v : I := ⟨0,le_rfl,by norm_num⟩
  have a := seen_travel (s:=s) (v:=v) s.property.1
  exact (@measurable_id _ (enlargedPast s)).prodMk
    (a.fst.prodMk (seen_travel (s:=s) le_rfl).fst)

theorem Seen.initial_past (a : Seen s A) (d : Regular D) (h : WeakSDE D y i F U) :
    ∃ T, MeasurableSet[enlargedPast s] T ∧
      initial ⁻¹' A =ᵐ[enlargedLaw F] T := by
  obtain ⟨H,k,e⟩ := MeasurableSpace.measurableSet_comap.mp a.knows
  let T := {z | (startReading s z).2.1 ≤ s.val} ∩ (startReading s ⁻¹' H)
  refine ⟨T,(measurableSet_le (startReading_meas s).snd.fst measurable_const).inter
    (startReading_meas s k),?_⟩
  have b := (duration d h.toProcess).and h.toProcess.histories
  rw [← h.projection] at b
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable b] with z hz
  have l : (travel z.1 0).1 = (entryState z.1).1 :=
    congrArg Prod.fst (hz.2.2.2.2.1 0 ⟨le_rfl,hz.1.1⟩)
  have u (j : (entryState z.1).1 ≤ s.val) : reveal s (initial z) = startReading s z := by
    have q : (travel z.1 s.val).1 = min (exitState z.1).1 s.val := by
      rw [hz.2.2.2.2.2.2.2.2 _ s.property]
      exact max_eq_right (le_min j hz.1.2.1.le) |>.trans (min_comm _ _)
    simp only [reveal,initial,startReading,l,q]
  constructor
  · intro v
    have j := a.begun _ v
    refine ⟨l.le.trans j,?_⟩
    rw [← e] at v
    change startReading s z ∈ H
    rw [← u j]
    exact v
  intro v
  rw [← e]
  change reveal s (initial z) ∈ H
  rw [u (l.ge.trans v.1)]
  exact v.2

end Renewal
end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
