/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossActionBulk

/-! # Strict convexity forces every instantaneous velocity to be the bulk velocity -/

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

namespace Gross.Action
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {B E : Y → ℝ} {X : Y → ℝ → Space}


variable (e : Data D W A M ρ S J) (h : SpatialLaw D ρ S μ B E X)

theorem Data.work_int (e : Data D W A M ρ S J) (h : SpatialLaw D ρ S μ B E X) :
    Integrable (fun p => ⟪bulk ρ J (observedAt X p),pathSpeed X p⟫) (population μ B E) := by
  let := finite_population h
  refine (integrable_const (SI.light * SI.light)).mono'
    (meas_inner (e.bulk_meas.comp (observedAt_meas h)) (velocity h)).aestronglyMeasurable ?_
  filter_upwards [e.bulk_bound h] with p k
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul k (Current.speed (h.motion p.2) p.1) (norm_nonneg _) light_pos.le)

theorem Data.rigid (e : Data D W A M ρ S J) (h : SpatialLaw D ρ S μ B E X)
    (r : Matches D J μ X) (l : Sharp D ρ J μ X) :
    ∀ᵐ p ∂population μ B E, pathSpeed X p = bulk ρ J (observedAt X p) := by
  let f (p : ℝ × Y) := ‖bulk ρ J (observedAt X p)-pathSpeed X p‖^2
  have i := e.bulk_square_int h
  have j := (e.work_int h).const_mul (2:ℝ)
  have k : Integrable (fun p => ‖pathSpeed X p‖^2) (population μ B E) :=
    (derivative_square_int h).integrableOn
  have m : Integrable f (population μ B E) := by
    simp only [f,norm_sub_sq_real]
    exact (i.sub j).add k
  have n : ∀ᵐ p ∂population μ B E, 0 ≤ f p := ae_of_all _ fun _ => sq_nonneg _
  have z : (∫ p, f p ∂population μ B E) = 0 := by
    apply le_antisymm _ (integral_nonneg_of_ae n)
    simp only [f,norm_sub_sq_real]
    rw [integral_add (i.sub' j) k,integral_sub i j,integral_const_mul,e.bulk_square h,
      e.work h r,live_bound h]
    linarith only [e.total_action h l]
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae n m).mp z] with p hp
  have a : ‖bulk ρ J (observedAt X p)-pathSpeed X p‖^2 = 0 := hp
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp a))).symm

end Gross.Action

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
