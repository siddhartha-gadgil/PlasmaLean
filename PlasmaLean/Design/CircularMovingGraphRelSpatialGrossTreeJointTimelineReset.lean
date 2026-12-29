/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointTimelineNoise

/-! # Conditional law of the momentum reset during a future time interval -/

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
set_option synthInstance.maxSize 512


open Stochastic

namespace Timeline

variable {s : FourTracks D y b P w α} {q : Helium s} {t v : I} {j : Fin 3}


variable {E : Set Outcome} {f g : Outcome → ℝ}


def during (t v : I) := {z : Quadruple | z.2.2.2 ∈ Ico t.val v.val}

theorem during_meas (t v : I) : MeasurableSet (during t v) :=
  measurable_snd.snd.snd measurableSet_Ico

open scoped Classical

def reset (φ : Space → ℝ) (t v : I) : Outcome → ℝ :=
  onThermal fun z => if z.2.1 ∈ during t v then φ (Helium.after z) else 0

/-- On any observation before the conversion, one may also select
the interval of a future conversion. Each integrable centered
statistic of the new momentum still has zero conditional mean. -/
theorem reset_centered (a : Observed t E) (v : I) {φ : Space → ℝ}
    (h : Integrable φ b.ash.law) (k : (∫ x, φ x ∂b.ash.law) = 0) :
    Centered q E (reset φ t v) := by
  let A := (Sum.inl : Quadruple → Outcome) ⁻¹' E ∩ during t v
  let R := (Sum.inr : Converted → Outcome) ⁻¹' E
  let l := A.indicator (fun _ => (1:ℝ))
  let j := fun z : Converted => (z.2.1,Helium.after z)
  let g := fun z : ConversionMark => l z.1 * φ z.2
  let w := fun z : Converted => if z.2.1 ∈ during t v then φ (Helium.after z) else 0
  have m : MeasurableSet R := measurable_inr a.meas
  have eq : R.indicator w = g ∘ j := by
    funext z
    by_cases e : z.2.1 ∈ during t v
    · have r : z ∈ R ↔ Sum.inl z.2.1 ∈ E := a.knows.2.2 z e.1
      by_cases d : z ∈ R
      · simp [g,l,j,A,w,e,d,r.mp d]
      simp [g,l,j,A,w,e,d,mt r.mpr d]
    simp [g,l,j,A,w,e,indicator]
  have := s.alphaPaths.finite
  have : IsFiniteMeasure (conversions s.joint) := by unfold conversions; infer_instance
  have i : Integrable l (conversions s.joint) :=
    (integrable_const _).indicator (a.start.full.inter (during_meas t v))
  have d : MeasurePreserving j q.joint ((conversions s.joint).prod b.ash.law) :=
    ⟨measurable_snd.fst.prodMk Helium.after_meas,q.momentum⟩
  have f : Integrable g ((conversions s.joint).prod b.ash.law) := i.mul_prod h
  apply thermal a.meas (g:=w)
  · rw [← integrable_indicator_iff m,eq]
    exact (d.integrable_comp f.aestronglyMeasurable).mpr f
  rw [← integral_indicator m,eq]
  exact (Tags.pull_integral d f).trans ((integral_prod_mul l φ).trans (by rw [k,mul_zero]))

end Timeline

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
