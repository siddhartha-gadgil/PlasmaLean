/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointHelium

/-! # No missing fast or thermal trajectory in the split law -/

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
open Rel.Kernel.Local Rel.Transfer
open Rel.Kernel.Local.Reaction (Outlet takeD takeT outlet_D outlet_T draws)
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic

open Renewal

variable {D W : Set Space} {y z : SI.System W} {i : Fin 4} {P : Parameters} {b : Calibrated}
    {w : ℝ → Space → Mild.Cell} {κ M L : ℝ} {a : State → ℝ}
    {F : Measure Book} {U : Fin 3 → I → Enlarged → ℝ}


variable {A : PhaseMoment.Field Space} {α : Fin 6 → ℝ} {u : Mild.Cell}


-- A conversion mark groups four histories with their Wiener drivers.
set_option synthInstance.maxSize 256


namespace Helium

variable {s : FourTracks D y b P w α} (q : Helium s)


def joint := tagged q.law q.kernel

theorem finite : IsFiniteMeasure q.joint :=
  let _ := q.thermal.finite
  let _ := q.markov
  tagged_finite q.law q.kernel

theorem paths : q.joint.map Prod.fst = enlargedLaw q.law :=
  let _ := q.thermal.finite
  let _ := q.markov
  tagged_fst

theorem marked : q.joint.map Prod.snd = (Joint.conversions s.joint).prod b.ash.law :=
  q.previous

theorem prior : q.joint.map (Prod.fst ∘ Prod.snd) = Joint.conversions s.joint := by
  rw [← Measure.map_map measurable_fst measurable_snd,q.marked]
  exact Measure.fst_prod

theorem complete : q.joint.map (Prod.fst ∘ Prod.snd) + survivors s.joint = s.joint := by
  rw [q.prior,conversions_survivors]

theorem inherited {R : Quadruple → Prop} (h : ∀ᵐ x ∂s.joint, R x) :
    ∀ᵐ z ∂q.joint, R z.2.1 := by
  have v : ∀ᵐ x ∂Joint.conversions s.joint, R x := ae_restrict_of_ae h
  rw [← q.prior] at v
  exact ae_of_ae_map measurable_snd.fst.aemeasurable v

theorem thermal_started : started q.law = enlargedLaw q.law :=
  Measure.restrict_eq_self_of_ae_mem q.starts

end Helium

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
