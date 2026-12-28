/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeActive

/-! # An actual law on causal spatial paths at the limit -/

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

variable {W D : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {μ ν : Measure Code} {P : Measure Stack} {u : Code} {H : Stack}
variable {n : ℕ}
variable {N : ℕ → FiniteMeasure Code} {Q : FiniteMeasure Code}
    {a : Schedule} {L : Filter ℕ}

theorem observable : Observable (birth (D:=D)) death walk :=
  ⟨begin_meas.comp measurable_subtypeVal,end_meas.comp measurable_subtypeVal,
    piece_meas.joint.comp (measurable_fst.prodMk (measurable_subtypeVal.comp measurable_snd))⟩

theorem Sequence.velocities (p : Sequence a D y i h N L Q) :
    Splice.velocities (Tree.law D Q) birth death walk =
      Splice.velocities (Q : Measure Code) beginAt endAt (fun u => path u) := by
  let := p.finite
  ext A m
  have b : Measurable (A.indicator (1 : Event × Space → ℝ≥0∞)) := measurable_const.indicator m
  rw [← lintegral_indicator_one m,← lintegral_indicator_one m,observable.test b,
    piece_meas.test b]
  conv_rhs => rw [← p.recover,lintegral_map (piece_meas.score_meas b) measurable_subtypeVal]
  rfl

theorem Sequence.spatial [L.NeBot] (p : Sequence a D y i h N L Q)
    (l : Enclosed D y i) :
    SpatialLaw D ((y.u i).moment h) (Windows.transfer y i h) (Tree.law D Q) birth death walk := by
  obtain ⟨A,M,e⟩ := l.data (p.prepared 0).regular (p.prepared 0).positive
  have j : Admitted D ((y.u i).moment h) (Windows.transfer y i h) :=
    ⟨l.1,W,A,_,M,e.region,e.law⟩
  refine ⟨j,p.finite,observable.begins,observable.ends,observable.joint.fst.snd,
    fun u => Splice.causal_iff.mp u.property,?_,?_,?_⟩
  · have w := p.starts
    rw [← p.recover,Measure.map_map left_meas measurable_subtypeVal] at w
    exact w
  · have w := p.ends
    rw [← p.recover,Measure.map_map right_meas measurable_subtypeVal] at w
    exact w
  intro t ht A k
  have w := p.active ht k
  rw [← p.recover,Measure.map_apply measurable_subtypeVal (sight_meas _ _ k)] at w
  exact w

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
