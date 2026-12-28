/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossCurrentVelocity

/-! # Pathwise vector readings and their integrals in time -/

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

namespace Gross.Current
open scoped Interval
open Gross.Clock Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {B E : Y → ℝ} {X : Y → ℝ → Space}


def line (X : Y → ℝ → Space) (F : C(Space,Space)) (s t : ℝ) (y : Y) :=
  ∫ u in s..t, testVelocity X F u y

theorem vector_bound (h : SpatialLaw D ρ S μ B E X) (F : C(Space,Space)) :
    ∃ C, ∀ y t, ‖F (X y t)‖ ≤ C := by
  obtain ⟨_,_,_,_,_,w,_⟩ := h.accepted
  obtain ⟨C,k⟩ := w.reg.bd.isCompact_closure.exists_bound_of_continuousOn F.continuous.continuousOn
  exact ⟨C,fun y t => k _ ((h.motion y).stays _)⟩

theorem joint_integrable (h : SpatialLaw D ρ S μ B E X) (F : C(Space,Space))
    (s t : ℝ) : Integrable (Function.uncurry (testVelocity X F))
      ((volume.restrict (Ioc s t)).prod μ) := by
  let := h.finite
  let : IsFiniteMeasure (volume.restrict (Ioc s t)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  obtain ⟨C,k⟩ := vector_bound h F
  apply (integrable_const (C*SI.light)).mono' (test_meas h F).aestronglyMeasurable
  filter_upwards with p
  exact (norm_inner_le_norm _ _).trans (mul_le_mul (k p.2 p.1)
    (speed (h.motion p.2) p.1) (norm_nonneg _) ((norm_nonneg _).trans (k p.2 p.1)))

theorem current_int (h : SpatialLaw D ρ S μ B E X) (F : C(Space,Space))
    (s t : ℝ) : IntervalIntegrable (current μ X F) volume s t := by
  let := h.finite
  rw [intervalIntegrable_iff]
  exact (joint_integrable h F _ _).integral_prod_left

theorem line_int (h : SpatialLaw D ρ S μ B E X) (F : C(Space,Space)) (st : s ≤ t) :
    Integrable (line X F s t) μ := by
  let := h.finite
  unfold line
  simp only [intervalIntegral.integral_of_le st]
  exact (joint_integrable h F s t).integral_prod_right

theorem fubini (h : SpatialLaw D ρ S μ B E X) (F : C(Space,Space)) (st : s ≤ t) :
    (∫ y, line X F s t y ∂μ) = ∫ u in s..t, current μ X F u := by
  let := h.finite
  simp only [line,current,intervalIntegral.integral_of_le st]
  exact (integral_prod_symm _ (joint_integrable h F s t)).symm.trans
    (integral_prod _ (joint_integrable h F s t))

theorem displacement_int (h : SpatialLaw D ρ S μ B E X) (f : Field)
    (st : s ≤ t) : Integrable (displacement X f s t) μ := by
  let := h.finite
  obtain ⟨C,k⟩ := vector_bound h f.v
  have l (s : ℝ) : Measurable (fun y => X y s) :=
    h.joint.comp (measurable_const.prodMk measurable_id)
  apply (integrable_const (C*(SI.light*(t-s)))).mono'
    (meas_inner (f.v.continuous.measurable.comp (l s)) ((l t).sub (l s))).aestronglyMeasurable
  filter_upwards with y
  have n : ‖X y t-X y s‖ ≤ SI.light*(t-s) := by
    rw [← dist_eq_norm,dist_comm]
    exact (h.motion y).speed _ _ st
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul (k y s) n (norm_nonneg _) ((norm_nonneg _).trans (k y s)))

end Gross.Current

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
