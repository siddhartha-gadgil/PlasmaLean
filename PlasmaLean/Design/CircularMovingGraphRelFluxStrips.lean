/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFluxAperture

/-! # Translation across the boundary of a measurable volume -/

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
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Grey


namespace Aperture

/-- A point belongs to the translated region precisely when its
position a displacement w earlier belonged to D. -/
def shift (D : Set Space) (w : Space) := (fun z => z-w) ⁻¹' D

variable {D : Set Space} {f : Space → ℝ}

theorem measurable (md : MeasurableSet D) (w : Space) : MeasurableSet (shift D w) :=
  md.preimage (show Measurable (fun z : Space => z-w) by fun_prop)

theorem shifted_integrable (bd : Bornology.IsBounded D) (cf : Continuous f) (w : Space) :
    IntegrableOn f (shift D w) := by
  have k := bd.isCompact_closure.image (show Continuous (fun z : Space => z+w) by fun_prop)
  apply (cf.continuousOn.integrableOn_compact k).mono_set
  intro z hz
  exact ⟨z-w,subset_closure hz,sub_add_cancel _ _⟩

theorem shift_integral (md : MeasurableSet D) (w : Space) (f : Space → ℝ) :
    (∫ z in shift D w, f z) = ∫ z in D, f (z+w) := by
  rw [← integral_indicator (measurable md w),← integral_indicator md,
    ← integral_add_right_eq_self ((shift D w).indicator f) w]
  apply integral_congr_ae
  filter_upwards with z
  have e : z+w ∈ shift D w ↔ z ∈ D := by
    change z+w-w ∈ D ↔ _
    rw [add_sub_cancel_right]
  by_cases hz : z ∈ D
  · rw [indicator_of_mem (e.mpr hz),indicator_of_mem hz]
  rw [indicator_of_notMem (mt e.mp hz),indicator_of_notMem hz]

/-- Only the two boundary strips remain. They need no boundary
smoothness and may each have nonzero mass. -/
theorem strips (md : MeasurableSet D) (bd : Bornology.IsBounded D) (cf : Continuous f)
    (w : Space) :
    (∫ z in shift D w \ D, f z) - (∫ z in D \ shift D w, f z) =
    (∫ z in D, f (z+w)) - (∫ z in D, f z) := by
  have a := shifted_integrable bd cf w
  have d : IntegrableOn f D :=
    (cf.continuousOn.integrableOn_compact bd.isCompact_closure).mono_set subset_closure
  have i := (measurable md w).inter md
  have left : shift D w \ D = shift D w \ (shift D w ∩ D) := by ext; simp
  have right : D \ shift D w = D \ (shift D w ∩ D) := by ext; simp
  rw [left,right,setIntegral_sdiff i a inter_subset_left,setIntegral_sdiff i d inter_subset_right,
    shift_integral md w]
  ring

end Aperture

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
