/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointBetween

/-! # A stopped martingale increment is centered for every proposal -/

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


def Fluctuation (μ : Measure Piece) (X : ℝ → Book → ℝ) :=
  ∀ s v : I, Integrable (changeOn X s v) μ

theorem Centered.single (b : Centered μ X) (i : Fluctuation μ X) (m : Measurable r)
    (a : Seen s A) (j : s ≤ v) (h : 0 ≤ p.1) :
    (∫ z, children r (A.indicator (changeOn X s v)) (p,z) ∂μ) = 0 := by
  rcases le_or_gt p.1 s.val with k | k
  · have e := a.retained m h k
    have l := a.tail m h
    simp_rw [trial_before r X A j k]
    rw [integral_add ((i s v).indicator e.meas) ((i s v).indicator l.meas),
      integral_indicator e.meas,integral_indicator l.meas,b s v j _ e,b s v j _ l,add_zero]
  rcases le_or_gt p.1 v.val with d | d
  · let c : I := ⟨p.1,h,d.trans v.property.2⟩
    have k' : s < c := k
    have j' : c ≤ v := d
    have e := (a.mono k'.le).selected (p:=p) m rfl
    simp_rw [trial_between r X a k' j' (p:=p) rfl]
    rw [integral_sub ((i s v).indicator a.meas) ((i c v).indicator e.meas),
      integral_indicator a.meas,integral_indicator e.meas,b s v j _ a,b c v j' _ e,sub_zero]
  simp_rw [trial_after r X a j d]
  rw [integral_indicator a.meas,b s v j _ a]

theorem change_meas (m : Measurable (Function.uncurry X)) (s v : I) :
    Measurable (changeOn X s v) :=
  (m.comp ((measurable_const.min measurable_snd.snd).prodMk measurable_fst.fst)).sub
    (m.comp ((measurable_const.min measurable_snd.snd).prodMk measurable_fst.fst))

theorem Centered.step [IsFiniteMeasure μ] (h : Centered μ X) (i : Fluctuation μ X)
    (b : Fluctuation (bisect r μ) X) (m : Measurable r)
    (n : Measurable (Function.uncurry X)) : Centered (bisect r μ) X := by
  intro s v j A a
  rw [← integral_indicator a.meas,offspring m ((change_meas n s v).indicator a.meas)
    ((b s v).indicator a.meas)]
  exact integral_eq_zero_of_ae (proposal_pos.mono fun _ p => h.single i m a j p)

end Renewal
end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
