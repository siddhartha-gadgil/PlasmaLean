/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointTrackRecord

/-! # Integration over piece histories after one proposed cut -/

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


def children (r : State → ℝ) (f : Piece → ℝ) : Attempt → ℝ :=
  (accepts r)ᶜ.indicator (f ∘ Prod.snd) + (accepts r).indicator (f ∘ earlier) +
    (accepts r).indicator (f ∘ later)

theorem accepted_children {z : Attempt} (h : z ∈ accepts r) (f : Piece → ℝ) :
    children r f z = f (earlier z) + f (later z) := by
  simp [children,h]

theorem rejected_children {z : Attempt} (h : z ∉ accepts r) (f : Piece → ℝ) :
    children r f z = f z.2 := by simp [children,h]

theorem offspring [IsFiniteMeasure μ] (m : Measurable r)
    {f : Piece → ℝ} (a : Measurable f) (b : Integrable f (bisect r μ)) :
    (∫ z, f z ∂bisect r μ) = ∫ p, ∫ z, children r f (p,z) ∂μ ∂proposals := by
  rw [bisect,integrable_add_measure] at b
  obtain ⟨c,d⟩ := integrable_add_measure.mp b.1
  have h := accepts_meas m
  have x : Integrable ((accepts r)ᶜ.indicator (f ∘ Prod.snd)) (proposals.prod μ) :=
    (integrable_indicator_iff h.compl).mpr (c.comp_measurable measurable_snd)
  have y : Integrable ((accepts r).indicator (f ∘ earlier)) (proposals.prod μ) :=
    (integrable_indicator_iff h).mpr (d.comp_measurable earlier_meas)
  have z : Integrable ((accepts r).indicator (f ∘ later)) (proposals.prod μ) :=
    (integrable_indicator_iff h).mpr (b.2.comp_measurable later_meas)
  rw [← integral_prod (children r f) ((x.add y).add z),bisect,integral_add_measure b.1 b.2,
    integral_add_measure c d,integral_map measurable_snd.aemeasurable a.aestronglyMeasurable,
    integral_map earlier_meas.aemeasurable a.aestronglyMeasurable,
    integral_map later_meas.aemeasurable a.aestronglyMeasurable,children,
    integral_add' (x.add y) z,integral_add' x y,integral_indicator h.compl,
    integral_indicator h,integral_indicator h]
  rfl

end Renewal
end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
